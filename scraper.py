#!/usr/bin/env python3
"""
FitCart España — Scraper Automático Multi-Folleto (Lidl ES + DIA ES) v4
Mejoras clave para evitar que las ofertas dejen de actualizarse:
- Pre-filtrado rápido local: descarta páginas sin precios o de bazar antes de llamar a Groq (ahorra >50% de tiempo y tokens)
- Fallback automático de modelo Groq (llama-3.3-70b-versatile -> llama-3.1-8b-instant) si se alcanza cuota
- Intercepción de red en Playwright para capturar PDFs dinámicos de DIA
- Tiempos optimizados para completarse sobradamente dentro del límite de GitHub Actions
- Añade fecha de actualización (actualizado) a cada oferta para que la app muestre la frescura real
"""

import asyncio
import json
import os
import re
import time
import sys
from datetime import date, timedelta
from urllib.parse import parse_qs, urljoin, urlparse

import pymupdf
import pytesseract
from curl_cffi import requests as cffi_requests
from groq import Groq, RateLimitError
from PIL import Image

try:
    from playwright.async_api import async_playwright
    PLAYWRIGHT_DISPONIBLE = True
except Exception:
    PLAYWRIGHT_DISPONIBLE = False


# Configuración (sobrescribible con variables de entorno en GitHub Actions)
MODELO_PREFERIDO = os.environ.get("GROQ_MODEL", "openai/gpt-oss-20b")
PAUSA_ENTRE_PAGINAS_SEG = float(os.environ.get("PAUSA_PAGINAS_SEG", "5.0"))
URL_TIENDA_DIA = os.environ.get(
    "URL_TIENDA_DIA",
    "https://www.dia.es/tiendas/buscador-folletos/madrid/madrid/28017/9870",
)
MAX_FOLLETOS_POR_SUPER = int(os.environ.get("MAX_FOLLETOS_POR_SUPER", "3"))
MAX_PAGINAS_POR_FOLLETO = int(os.environ.get("MAX_PAGINAS_POR_FOLLETO", "45"))
HOY_ISO = date.today().isoformat()


def limpiar_precio(valor) -> float:
    if valor is None or valor == "":
        return 0.0
    if isinstance(valor, (int, float)):
        return float(valor)
    txt = str(valor).replace(",", ".").strip()
    m_esp = re.match(r"^(\d{1,3})\s+(\d{2})$", txt)
    if m_esp:
        return float(f"{m_esp.group(1)}.{m_esp.group(2)}")
    match = re.search(r"\d+(?:\.\d+)?", txt)
    return float(match.group(0)) if match else 0.0


def limpiar_entero(valor):
    if valor is None or valor == "":
        return None
    if isinstance(valor, (int, float)):
        return int(round(abs(valor)))
    m = re.search(r"\d+", str(valor))
    return int(m.group(0)) if m else None


def normalizar_tag(tag_raw: str, nombre_prod: str = "") -> str:
    t = (str(tag_raw) + " " + str(nombre_prod)).lower()
    if any(
        x in t
        for x in [
            "prot", "carn", "pesc", "pollo", "pavo", "terner", "cerdo", "marisc",
            "huevo", "atun", "atún", "jamon", "jamón", "lomo", "embut", "mejill",
            "chipir", "salm", "boquer", "anchoa", "merluz", "bacalao", "gamba",
            "langost", "vieira", "fuet", "chorizo", "sardina", "solomillo", "pechuga",
            "hamburgues", "filete", "dorada", "lubina", "pulpo", "calamar", "tofu",
        ]
    ):
        return "proteina"
    if any(
        x in t
        for x in [
            "carb", "past", "arroz", "pan", "patat", "cereal", "avena", "harin",
            "legumb", "lentej", "garbanz", "alubia", "nacho", "macarr", "espaguet",
            "tostada", "galleta", "tortita", "quinoa", "cuscus", "cuscús", "gnocchi",
        ]
    ):
        return "carbo"
    if any(
        x in t
        for x in [
            "verd", "frut", "hort", "ensal", "tomat", "kiwi", "calabaz", "crema",
            "manzan", "platan", "plátan", "ceboll", "pimiento", "brocoli", "brócoli",
            "espinac", "lechug", "aguacat", "naranj", "fresa", "pepino", "zanahor",
            "calabac", "berenjen", "champi", "seta", "uva", "pera", "mandarin", "limon",
        ]
    ):
        return "verdura"
    if any(
        x in t
        for x in [
            "lact", "queso", "lech", "yogur", "mantequ", "kefir", "kéfir",
            "reques", "cuajada", "bebida de", "almendra", "soja", "skyr", "mozzarella",
        ]
    ):
        return "lacteo"
    return "otro"


def pagina_parece_alimentacion(txt: str) -> bool:
    """Filtra páginas sin precios o puramente de bazar/herramientas antes de gastar cuota Groq."""
    if len(txt.strip()) < 45:
        return False
    # Debe tener al menos un número que parezca precio (ej: 1,99 / 2.49 / €)
    if not re.search(r"(€|\d+[.,]\d{2})", txt):
        return False
    low = txt.lower()
    palabras_bazar = [
        "parkside", "esmara", "livergy", "silvercrest", "crivit", "taladro",
        "sudadera", "pantalón", "zapatillas", "colchón", "aspirador", "juguete",
        "destornillador", "bricolaje", "ropa interior", "calcetines",
    ]
    palabras_comida = [
        "€/kg", "/kg", "/l", "g ", "gr", "ml", "pollo", "pavo", "queso", "leche",
        "yogur", "pan", "tomate", "aceite", "atún", "atun", "jamón", "jamon",
        "fruta", "verdura", "pescado", "carne", "arroz", "pasta", "café", "cafe",
        "agua", "cerveza", "vino", "galleta", "chocolate", "huevo", "patata",
        "salmón", "salmon", "merluza", "lomo", "filete", "fresco", "congelado",
        "unidad", "pack", "2ª unidad", "descuento", "ahorra",
    ]
    hits_bazar = sum(1 for w in palabras_bazar if w in low)
    hits_comida = sum(1 for w in palabras_comida if w in low)
    if hits_bazar >= 2 and hits_comida == 0:
        return False
    return True


def extraer_gramos_envase(nombre: str):
    m = re.search(r"(\d+(?:[.,]\d+)?)\s*(g|gr|ml)\b", nombre.lower())
    if m:
        val = float(m.group(1).replace(",", "."))
        if 15 <= val < 950:
            return val
    return None


def validar_y_calcular_descuento(
    nombre: str,
    precio_raw,
    precio_socio_raw,
    precio_anterior_raw,
    precio_kg_raw,
    dto_explicito_raw,
    unidad: str,
):
    p_base = limpiar_precio(precio_raw)
    p_socio = limpiar_precio(precio_socio_raw)
    p_ant = limpiar_precio(precio_anterior_raw)
    p_kg = limpiar_precio(precio_kg_raw)
    dto_exp = limpiar_entero(dto_explicito_raw)

    if dto_exp is not None and not (3 <= dto_exp <= 70):
        dto_exp = None

    if p_base > 120:
        p_base = round(p_base / 100, 2)
    if p_socio > 120:
        p_socio = round(p_socio / 100, 2)
    if p_ant > 120:
        p_ant = round(p_ant / 100, 2)

    candidatos_validos = [x for x in [p_socio, p_base] if x > 0]
    if not candidatos_validos:
        return 0.0, 0.0, (round(p_kg, 2) if p_kg > 0 else None), 0, 0.0

    p_final = min(candidatos_validos)
    p_ref = p_ant if p_ant > p_final else (max(candidatos_validos) if len(candidatos_validos) > 1 else p_final)

    if p_kg > 0 and p_ref > p_final:
        if abs(p_ref - p_kg) / max(p_kg, 0.01) <= 0.06:
            p_ref = p_final

    gramos = extraer_gramos_envase(nombre)
    if gramos and p_ref > p_final and unidad.lower() not in ("kg", "l", "litro"):
        precio_kg_estimado = p_final * (1000.0 / gramos)
        if abs(p_ref - precio_kg_estimado) / max(precio_kg_estimado, 0.01) <= 0.15:
            if p_kg <= 0:
                p_kg = round(p_ref, 2)
            p_ref = p_final

    if p_ref > p_final:
        dto_calc = int(round(((p_ref - p_final) / p_ref) * 100))
        if dto_calc >= 65:
            if dto_exp and abs(dto_calc - dto_exp) <= 5:
                pass
            else:
                if p_kg <= 0 and p_ref >= p_final * 2.5:
                    p_kg = round(p_ref, 2)
                p_ref = p_final

    if p_ref <= p_final and dto_exp:
        p_ref = round(p_final / (1.0 - dto_exp / 100.0), 2)

    p_ref = round(max(p_ref, p_final), 2)
    p_final = round(p_final, 2)
    dto_final = int(round(((p_ref - p_final) / p_ref) * 100)) if p_ref > p_final else 0
    if dto_final >= 75 and not (dto_exp and dto_exp >= 75):
        p_ref = p_final
        dto_final = 0

    ahorro = round(max(0.0, p_ref - p_final), 2)
    return p_ref, p_final, (round(p_kg, 2) if p_kg > 0 else None), dto_final, ahorro


def extraer_json_robusto(texto: str) -> dict:
    decoder = json.JSONDecoder()
    for idx in range(len(texto)):
        if texto[idx] == "{":
            try:
                obj, _ = decoder.raw_decode(texto[idx:])
                if isinstance(obj, dict) and "ofertas" in obj:
                    return obj
            except Exception:
                continue
    return {"ofertas": []}


def obtener_lista_modelos_groq(client: Groq, preferido: str) -> list:
    """Devuelve lista ordenada de modelos válidos para rotar carga y hacer fallback."""
    excluidos = (
        "whisper", "guard", "safeguard", "prompt-guard", "tts",
        "orpheus", "playai", "allam", "embed", "vision", "audio",
    )
    orden_deseado = [
        preferido,
        "openai/gpt-oss-20b",
        "openai/gpt-oss-120b",
        "qwen/qwen3.8-27b",
        "llama-3.3-70b-versatile",
        "llama-3.1-8b-instant",
    ]
    try:
        disponibles = [
            m.id
            for m in client.models.list().data
            if not any(x in m.id.lower() for x in excluidos)
        ]
    except Exception as e:
        print(f"⚠️ No se pudo listar modelos Groq ({e}); usando lista por defecto.")
        return ["openai/gpt-oss-20b", "openai/gpt-oss-120b", "qwen/qwen3.8-27b"]

    seleccion = []
    for pref in orden_deseado:
        if not pref:
            continue
        for m in disponibles:
            if pref.lower() == m.lower() and m not in seleccion:
                seleccion.append(m)
    for m in disponibles:
        if m not in seleccion:
            seleccion.append(m)

    return seleccion[:4] or ["openai/gpt-oss-20b", "qwen/qwen3.8-27b"]


def procesar_pdf_con_groq(
    doc: pymupdf.Document,
    supermercado: str,
    api_key: str,
    folleto_nombre: str = "Folleto semanal",
    validez_defecto: str = "Consulta vigencia en folleto",
    max_paginas: int = MAX_PAGINAS_POR_FOLLETO,
) -> list:
    total_pags = min(max_paginas, len(doc))
    print(f"[{supermercado}] '{folleto_nombre}' ({len(doc)} págs) -> analizando hasta {total_pags} págs...")

    client = Groq(api_key=api_key, timeout=30.0, max_retries=0)
    modelos_activos = obtener_lista_modelos_groq(client, MODELO_PREFERIDO)
    print(f"   🤖 Modelos Groq en rotación: {modelos_activos}")

    nombre_socio = "Lidl Plus" if supermercado == "Lidl" else "Club DIA"
    resultados = []
    saltadas = 0
    turno_modelo = 0

    for i in range(total_pags):
        if not modelos_activos:
            print("   ⛔ Todos los modelos Groq agotaron cuota diaria. Deteniendo este folleto.")
            break

        texto_nativo = doc[i].get_text().strip()
        if len(texto_nativo) > 250:
            txt = texto_nativo
        else:
            pix = doc[i].get_pixmap(dpi=130)
            img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
            try:
                txt = pytesseract.image_to_string(img, lang="spa", config="--psm 6", timeout=15)
            except RuntimeError:
                print(f"   ⚠️ Timeout OCR en pág {i+1}, saltando...")
                saltadas += 1
                continue

        if not pagina_parece_alimentacion(txt):
            saltadas += 1
            continue

        prompt = f"""Eres un extractor EXACTO de precios de folletos de supermercado en España.
Extrae TODOS los productos de alimentación y bebidas de esta página {i+1} del folleto "{folleto_nombre}" de {supermercado} España.

REGLAS CRÍTICAS ANTI-ERROR:
1. NUNCA confundas el precio por kilo/litro ("13,27 €/kg") con el precio anterior del producto.
   - "precio": precio normal del envase/unidad sin {nombre_socio}.
   - "precioSocio": precio final rebajado o con {nombre_socio} del MISMO envase. Si no hay rebaja, repite "precio".
   - "precioAnterior": SOLO si aparece explícitamente tachado ("antes X €") del MISMO envase. Si no, pon null.
   - "precioPorKg": si aparece €/kg o €/l, pon el número (ej. 13.27). Si no, null.
   - "descuentoExplicito": si aparece sello "-25%" pon 25. Si es "2ª ud al 50%" pon 25. Si no, null.
2. Usa PUNTO decimal (ej: 2.49). Corrige céntimos pegados ("249 €" -> 2.49).
3. Ignora droguería, limpieza, ropa, bazar, herramientas, mascotas o juguetes. Si no hay comida, devuelve {{"ofertas": []}}.
4. "tag" SOLO puede ser: "proteina", "carbo", "verdura", "lacteo", "otro".
5. Devuelve EXCLUSIVAMENTE JSON válido:
{{"ofertas": [{{"producto": "Nombre + marca + peso", "precio": 2.49, "precioSocio": 1.99, "precioAnterior": 2.49, "precioPorKg": 13.27, "descuentoExplicito": 20, "unidad": "pack", "tag": "proteina", "validez": "{validez_defecto}"}}]}}

Texto pág {i+1}:
{txt[:3500]}"""

        res = ""
        max_intentos = max(4, len(modelos_activos) + 1)

        for intento in range(max_intentos):
            if not modelos_activos:
                break

            modelo_actual = modelos_activos[(turno_modelo + intento) % len(modelos_activos)]
            try:
                print(f"   [{supermercado} | {folleto_nombre[:20]}] Pág {i+1}/{total_pags} ({modelo_actual})...")
                kwargs = dict(
                    model=modelo_actual,
                    messages=[{"role": "user", "content": prompt}],
                    temperature=0.05,
                    max_tokens=1500,
                )
                try:
                    res = client.chat.completions.create(
                        **kwargs, response_format={"type": "json_object"}
                    ).choices[0].message.content or ""
                except RateLimitError:
                    raise
                except Exception:
                    res = client.chat.completions.create(**kwargs).choices[0].message.content or ""
                break

            except RateLimitError as rl_err:
                msg_err = str(rl_err).lower()
                if "tokens per day" in msg_err or "tpd" in msg_err:
                    print(f"   🔄 Cuota diaria (TPD) agotada en {modelo_actual}. Retirándolo de la rotación.")
                    modelos_activos.remove(modelo_actual)
                    time.sleep(2)
                elif len(modelos_activos) > 1:
                    print(f"   ⏳ RateLimit temporal en {modelo_actual}. Probando siguiente modelo en 3s...")
                    time.sleep(3)
                else:
                    espera = min(25, 10 * (intento + 1))
                    print(f"   ⏳ RateLimit temporal en {modelo_actual}. Esperando {espera}s...")
                    time.sleep(espera)

            except Exception as exc:
                print(f"   ⚠️ Error Groq en pág {i+1} ({modelo_actual}): {exc}")
                time.sleep(3)

        turno_modelo += 1

        datos = extraer_json_robusto(res)
        for item in datos.get("ofertas", []):
            nombre = str(item.get("producto", "")).strip()
            if not nombre:
                continue
            unidad = str(item.get("unidad") or "ud").strip()
            p_norm, p_oferta, p_kg, dto, ahorro = validar_y_calcular_descuento(
                nombre=nombre,
                precio_raw=item.get("precio"),
                precio_socio_raw=item.get("precioSocio"),
                precio_anterior_raw=item.get("precioAnterior"),
                precio_kg_raw=item.get("precioPorKg"),
                dto_explicito_raw=item.get("descuentoExplicito"),
                unidad=unidad,
            )
            if not (0 < p_oferta < 250):
                continue

            resultados.append(
                {
                    "id": "",
                    "region": "ES",
                    "super": supermercado,
                    "supermercado": supermercado,
                    "producto": nombre,
                    "precio": p_norm,
                    "precioSocio": p_oferta,
                    "precioAnterior": p_norm if dto > 0 else None,
                    "precioPorKg": p_kg,
                    "descuentoPct": dto,
                    "ahorro": ahorro,
                    "unidad": unidad,
                    "tag": normalizar_tag(item.get("tag", "otro"), nombre),
                    "folleto": folleto_nombre,
                    "validez": str(item.get("validez") or validez_defecto).strip(),
                    "pagina": i + 1,
                    "actualizado": HOY_ISO,
                }
            )

        if i < total_pags - 1 and PAUSA_ENTRE_PAGINAS_SEG > 0:
            time.sleep(PAUSA_ENTRE_PAGINAS_SEG)

    print(f"   [{supermercado}] '{folleto_nombre}': {len(resultados)} ofertas extraídas ({saltadas} págs no-alimentación saltadas).")
    return deduplicar_ofertas(resultados)


def ordenar_ofertas(ofertas: list) -> list:
    return sorted(
        ofertas,
        key=lambda x: (x.get("descuentoPct", 0), x.get("ahorro", 0.0), -x.get("precioSocio", 0.0)),
        reverse=True,
    )


def deduplicar_ofertas(ofertas: list) -> list:
    mapa = {}
    for o in ofertas:
        sup = str(o.get("super", "")).strip().lower()
        clave = f"{sup}::{re.sub(r'[^a-z0-9]', '', str(o.get('producto', '')).lower())}"
        if not clave.endswith("::"):
            if clave not in mapa:
                mapa[clave] = o
            else:
                prev = mapa[clave]
                if (o["precioSocio"] < prev["precioSocio"]) or (
                    o["precioSocio"] == prev["precioSocio"] and o["descuentoPct"] > prev["descuentoPct"]
                ):
                    mapa[clave] = o
    return ordenar_ofertas(list(mapa.values()))


def procesar_pdf_con_groq(
    doc: pymupdf.Document,
    supermercado: str,
    api_key: str,
    folleto_nombre: str = "Folleto semanal",
    validez_defecto: str = "Consulta vigencia en folleto",
    max_paginas: int = MAX_PAGINAS_POR_FOLLETO,
) -> list:
    total_pags = min(max_paginas, len(doc))
    print(f"[{supermercado}] '{folleto_nombre}' ({len(doc)} págs) -> analizando hasta {total_pags} págs...")

    client = Groq(api_key=api_key, timeout=30.0, max_retries=0)
    modelos = obtener_lista_modelos_groq(client, MODELO_PREFERIDO)
    idx_modelo = 0
    print(f"   🤖 Modelos Groq disponibles (con fallback): {modelos[:3]}")

    nombre_socio = "Lidl Plus" if supermercado == "Lidl" else "Club DIA"
    resultados = []
    saltadas = 0

    for i in range(total_pags):
        texto_nativo = doc[i].get_text().strip()
        if len(texto_nativo) > 250:
            txt = texto_nativo
        else:
            pix = doc[i].get_pixmap(dpi=130)
            img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
            try:
                txt = pytesseract.image_to_string(img, lang="spa", config="--psm 6", timeout=15)
            except RuntimeError:
                print(f"   ⚠️ Timeout OCR en pág {i+1}, saltando...")
                continue

        if not pagina_parece_alimentacion(txt):
            saltadas += 1
            continue

        prompt = f"""Eres un extractor EXACTO de precios de folletos de supermercado en España.
Extrae TODOS los productos de alimentación y bebidas de esta página {i+1} del folleto "{folleto_nombre}" de {supermercado} España.

REGLAS CRÍTICAS ANTI-ERROR:
1. NUNCA confundas el precio por kilo/litro ("13,27 €/kg") con el precio anterior del producto.
   - "precio": precio normal del envase/unidad sin {nombre_socio}.
   - "precioSocio": precio final rebajado o con {nombre_socio} del MISMO envase. Si no hay rebaja, repite "precio".
   - "precioAnterior": SOLO si aparece explícitamente tachado ("antes X €") del MISMO envase. Si no, pon null.
   - "precioPorKg": si aparece €/kg o €/l, pon el número (ej. 13.27). Si no, null.
   - "descuentoExplicito": si aparece sello "-25%" pon 25. Si es "2ª ud al 50%" pon 25. Si no, null.
2. Usa PUNTO decimal (ej: 2.49). Corrige céntimos pegados ("249 €" -> 2.49).
3. Ignora droguería, limpieza, ropa, bazar, herramientas, mascotas o juguetes. Si no hay comida, devuelve {{"ofertas": []}}.
4. "tag" SOLO puede ser: "proteina", "carbo", "verdura", "lacteo", "otro".
5. Devuelve EXCLUSIVAMENTE JSON válido:
{{"ofertas": [{{"producto": "Nombre + marca + peso", "precio": 2.49, "precioSocio": 1.99, "precioAnterior": 2.49, "precioPorKg": 13.27, "descuentoExplicito": 20, "unidad": "pack", "tag": "proteina", "validez": "{validez_defecto}"}}]}}

Texto pág {i+1}:
{txt[:5000]}"""

        res = ""
        for intento in range(4):
            modelo_actual = modelos[min(idx_modelo, len(modelos) - 1)]
            try:
                print(f"   [{supermercado} | {folleto_nombre[:20]}] Pág {i+1}/{total_pags} ({modelo_actual})...")
                kwargs = dict(
                    model=modelo_actual,
                    messages=[{"role": "user", "content": prompt}],
                    temperature=0.05,
                    max_tokens=2048,
                )
                try:
                    res = client.chat.completions.create(
                        **kwargs, response_format={"type": "json_object"}
                    ).choices[0].message.content or ""
                except RateLimitError:
                    raise
                except Exception:
                    res = client.chat.completions.create(**kwargs).choices[0].message.content or ""
                break
            except RateLimitError as rl_err:
                msg_err = str(rl_err).lower()
                # Si se agotó cuota diaria (TPD) o llevamos 2 fallos seguidos, cambiar al siguiente modelo
                if ("tokens per day" in msg_err or "tpd" in msg_err or intento >= 1) and idx_modelo + 1 < len(modelos):
                    idx_modelo += 1
                    print(f"   🔄 Cuota agotada en {modelo_actual}. Cambiando a fallback: {modelos[idx_modelo]}")
                    time.sleep(3)
                else:
                    espera = min(20, 8 * (intento + 1))
                    print(f"   ⏳ RateLimit temporal en {modelo_actual}. Esperando {espera}s...")
                    time.sleep(espera)
            except Exception as exc:
                print(f"   ⚠️ Error Groq en pág {i+1}: {exc}")
                time.sleep(3)

        datos = extraer_json_robusto(res)
        for item in datos.get("ofertas", []):
            nombre = str(item.get("producto", "")).strip()
            if not nombre:
                continue
            unidad = str(item.get("unidad") or "ud").strip()
            p_norm, p_oferta, p_kg, dto, ahorro = validar_y_calcular_descuento(
                nombre=nombre,
                precio_raw=item.get("precio"),
                precio_socio_raw=item.get("precioSocio"),
                precio_anterior_raw=item.get("precioAnterior"),
                precio_kg_raw=item.get("precioPorKg"),
                dto_explicito_raw=item.get("descuentoExplicito"),
                unidad=unidad,
            )
            if not (0 < p_oferta < 250):
                continue

            resultados.append(
                {
                    "id": "",
                    "region": "ES",
                    "super": supermercado,
                    "supermercado": supermercado,
                    "producto": nombre,
                    "precio": p_norm,
                    "precioSocio": p_oferta,
                    "precioAnterior": p_norm if dto > 0 else None,
                    "precioPorKg": p_kg,
                    "descuentoPct": dto,
                    "ahorro": ahorro,
                    "unidad": unidad,
                    "tag": normalizar_tag(item.get("tag", "otro"), nombre),
                    "folleto": folleto_nombre,
                    "validez": str(item.get("validez") or validez_defecto).strip(),
                    "pagina": i + 1,
                    "actualizado": HOY_ISO,
                }
            )

        if i < total_pags - 1 and PAUSA_ENTRE_PAGINAS_SEG > 0:
            time.sleep(PAUSA_ENTRE_PAGINAS_SEG)

    print(f"   [{supermercado}] '{folleto_nombre}': {len(resultados)} ofertas extraídas ({saltadas} págs no-alimentación saltadas).")
    return deduplicar_ofertas(resultados)


def fecha_en_rango(f_ini_str: str, f_fin_str: str) -> bool:
    hoy = date.today()
    try:
        ini = date.fromisoformat(f_ini_str[:10]) if f_ini_str else hoy - timedelta(days=1)
        fin = date.fromisoformat(f_fin_str[:10]) if f_fin_str else hoy + timedelta(days=7)
        return (ini <= hoy + timedelta(days=3)) and (fin >= hoy)
    except Exception:
        return True


def obtener_folletos_lidl_es() -> list:
    session = cffi_requests.Session(impersonate="chrome124")
    urls_overview = [
        "https://endpoints.leaflets.schwarz/v4/overview?client_locale=lidl/es-ES",
        "https://endpoints.leaflets.schwarz/v4/overview?client_locale=lidl/es-ES&region_id=0",
    ]
    data = None
    for url_ov in urls_overview:
        try:
            print(f"[Lidl] Consultando API Schwarz: {url_ov}")
            resp = session.get(url_ov, timeout=25)
            if resp.status_code == 200:
                data = resp.json()
                break
        except Exception as e:
            print(f"   [Lidl] Reintento overview: {e}")

    if not data:
        print("⚠️ [Lidl] No se pudo obtener el listado de folletos.")
        return []

    flyers = []
    def buscar_flyers(obj):
        if isinstance(obj, dict):
            if ("flyerJson" in obj or "flyerIdentifier" in obj or "slug" in obj) and ("title" in obj or "name" in obj):
                flyers.append(obj)
            for v in obj.values():
                buscar_flyers(v)
        elif isinstance(obj, list):
            for it in obj:
                buscar_flyers(it)

    buscar_flyers(data)
    evitar = ["bazar", "moda", "hogar", "jardín", "jardin", "parkside", "crivit", "juguete", "bricolaje", "textil", "esmara", "viajes", "flores"]

    vistos = set()
    folletos_descargados = []

    for f in flyers:
        titulo = str(f.get("title") or f.get("name") or "Folleto Lidl").strip()
        if any(e in titulo.lower() for e in evitar):
            continue

        slug = f.get("flyerIdentifier") or f.get("slug")
        if not slug and f.get("flyerJson"):
            qs = parse_qs(urlparse(f["flyerJson"]).query)
            slug = qs.get("flyer_identifier", [None])[0]
        if not slug or slug in vistos:
            continue
        vistos.add(slug)

        try:
            url_flyer = f.get("flyerJson") or f"https://endpoints.leaflets.schwarz/v4/flyer?flyer_identifier={slug}&region_id=0&region_code=0"
            detalle = session.get(url_flyer, timeout=20).json()
            flyer_obj = detalle.get("flyer", detalle)
            f_ini = str(flyer_obj.get("startDate") or flyer_obj.get("validFrom") or f.get("startDate") or "")[:10]
            f_fin = str(flyer_obj.get("endDate") or flyer_obj.get("validTo") or f.get("endDate") or "")[:10]

            if not fecha_en_rango(f_ini, f_fin):
                continue

            pdf_url = flyer_obj.get("pdfUrl") or flyer_obj.get("hiResPdfUrl")
            if not pdf_url:
                continue

            validez = f"Del {f_ini} al {f_fin}" if (f_ini and f_fin) else "Folleto activo Lidl"
            print(f"[Lidl] Descargando: '{titulo}' ({validez})...")
            pdf_bytes = session.get(pdf_url, timeout=60).content
            if pdf_bytes[:4] == b"%PDF":
                folletos_descargados.append((titulo, validez, pdf_bytes))
            if len(folletos_descargados) >= MAX_FOLLETOS_POR_SUPER:
                break
        except Exception as e:
            print(f"   [Lidl] Aviso en folleto {slug}: {e}")

    return folletos_descargados


def obtener_folletos_dia_http(url_tienda: str) -> list:
    session = cffi_requests.Session(impersonate="chrome124")
    urls_a_probar = [
        url_tienda,
        url_tienda.replace("www.dia.es/tiendas/", "tutienda.dia.es/"),
        "https://www.dia.es/folleto",
        "https://folletosdia.es/",
    ]
    pdfs_vistos = set()
    folletos = []

    for u in urls_a_probar:
        try:
            r = session.get(u, timeout=20)
            if r.status_code != 200:
                continue
            html = r.text
            m_fecha = re.search(
                r"(Del\s+\d{1,2}\s+[a-zA-Z]+\s+al\s+\d{1,2}\s+[a-zA-Z]+|Válido\s+del\s+[^<\n]{5,35})",
                html,
                re.IGNORECASE,
            )
            validez = m_fecha.group(1).strip() if m_fecha else "Folleto activo DIA"

            patrones = [
                r'(https?://[^"\'\s<>]*folletosdia\.es[^"\'\s<>]*\.pdf)',
                r'href=["\']([^"\']*folleto-pdf/\d+[^"\']*)["\']',
                r'(https?://[^"\'\s<>]+\.pdf)',
            ]
            for pat in patrones:
                for m in re.finditer(pat, html, re.IGNORECASE):
                    pdf_url = urljoin(u, m.group(1))
                    if pdf_url in pdfs_vistos or any(b in pdf_url.lower() for b in ["bbll", "bases", "empleo", "privacidad", "cookies"]):
                        continue
                    pdfs_vistos.add(pdf_url)
                    pdf_r = session.get(pdf_url, headers={"Referer": u}, timeout=35)
                    if pdf_r.status_code == 200 and pdf_r.content[:4] == b"%PDF":
                        nombre = f"Folleto DIA #{len(folletos)+1}"
                        folletos.append((nombre, validez, pdf_r.content))
                        if len(folletos) >= MAX_FOLLETOS_POR_SUPER:
                            return folletos
        except Exception as e:
            print(f"   [DIA HTTP] Aviso en {u}: {e}")
    return folletos


async def obtener_folletos_dia_playwright(url_tienda: str) -> list:
    if not PLAYWRIGHT_DISPONIBLE:
        return []
    folletos = []
    vistos = set()
    urls_interceptadas = set()
    validez = "Folleto activo DIA"

    async with async_playwright() as p:
        browser = await p.chromium.launch(headless=True)
        context = await browser.new_context(
            user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
            accept_downloads=True,
        )
        page = await context.new_page()

        # Interceptar peticiones de red para cazar PDFs cargados por JS/iframes
        def on_response(resp):
            u = resp.url
            ct = (resp.headers.get("content-type") or "").lower()
            if (".pdf" in u.lower() or "application/pdf" in ct or "folleto-pdf" in u.lower()) and not any(
                b in u.lower() for b in ["bbll", "bases", "privacidad", "empleo"]
            ):
                urls_interceptadas.add(u)

        page.on("response", on_response)

        try:
            await page.goto(url_tienda, wait_until="domcontentloaded", timeout=35000)
            await page.wait_for_timeout(3500)
        except Exception as e:
            print(f"   [DIA Playwright] Aviso al cargar página: {e}")

        for sel in ["button:has-text('Aceptar')", "button#onetrust-accept-btn-handler"]:
            try:
                btn = page.locator(sel).first
                if await btn.is_visible(timeout=1500):
                    await btn.click()
                    await page.wait_for_timeout(800)
            except Exception:
                pass

        try:
            texto_pag = await page.inner_text("body")
            m_fecha = re.search(
                r"(Del\s+\d{1,2}\s+[a-zA-Z]+\s+al\s+\d{1,2}\s+[a-zA-Z]+|Válido\s+del\s+[^\n]{5,35})",
                texto_pag,
                re.IGNORECASE,
            )
            if m_fecha:
                validez = m_fecha.group(1).strip()
        except Exception:
            pass

        hrefs = await page.eval_on_selector_all(
            "a, iframe",
            "els => els.map(e => ({href: e.href || e.src || '', text: (e.innerText || '').trim()}))",
        )
        candidatos = [(u, "Folleto DIA") for u in urls_interceptadas]
        for x in hrefs:
            href = x["href"]
            if (
                href.startswith("http")
                and any(k in href.lower() for k in [".pdf", "folletosdia", "folleto-pdf"])
                and not any(bad in href.lower() for bad in ["bbll", "bases", "privacidad", "empleo"])
            ):
                candidatos.append((href, x["text"][:40] or "Folleto DIA"))

        for href, titulo in candidatos:
            if href in vistos:
                continue
            vistos.add(href)
            try:
                api_resp = await context.request.get(href, headers={"Referer": url_tienda}, timeout=30000)
                if api_resp.status == 200:
                    body = await api_resp.body()
                    if body[:4] == b"%PDF":
                        folletos.append((titulo or f"Folleto DIA #{len(folletos)+1}", validez, body))
                        if len(folletos) >= MAX_FOLLETOS_POR_SUPER:
                            break
            except Exception:
                pass

        await browser.close()
    return folletos


def main():
    sys.stdout.reconfigure(line_buffering=True)
    t0 = time.time()
    api_key = os.environ.get("GROQ_API_KEY", "").strip()
    if not api_key:
        raise RuntimeError("Falta la variable de entorno GROQ_API_KEY.")

    todas_ofertas = []

    # 1. Lidl ES
    try:
        folletos_lidl = obtener_folletos_lidl_es()
        print(f"[Lidl] Total folletos activos descargados: {len(folletos_lidl)}")
        for titulo, validez, pdf_bytes in folletos_lidl:
            doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
            ofertas = procesar_pdf_con_groq(doc, "Lidl", api_key, folleto_nombre=titulo, validez_defecto=validez)
            todas_ofertas.extend(ofertas)
    except Exception as e:
        print(f"⚠️ Error extrayendo Lidl: {e}")

    # 2. DIA ES
    try:
        folletos_dia = obtener_folletos_dia_http(URL_TIENDA_DIA)
        if not folletos_dia:
            print("[DIA] HTTP directo sin resultados, intentando con Playwright...")
            folletos_dia = asyncio.run(obtener_folletos_dia_playwright(URL_TIENDA_DIA))
        print(f"[DIA] Total folletos activos descargados: {len(folletos_dia)}")
        for titulo, validez, pdf_bytes in folletos_dia:
            doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
            ofertas = procesar_pdf_con_groq(doc, "DIA", api_key, folleto_nombre=titulo, validez_defecto=validez)
            todas_ofertas.extend(ofertas)
    except Exception as e:
        print(f"⚠️ Error extrayendo DIA: {e}")

    final = deduplicar_ofertas(todas_ofertas)
    for idx, o in enumerate(final, 1):
        o["id"] = f"ES_{o['super']}_{idx}"

    elapsed = round(time.time() - t0, 1)
    if not final:
        print(f"⚠️ No se extrajeron ofertas nuevas en {elapsed}s; se mantiene el ofertas.json previo.")
        return

    with open("ofertas.json", "w", encoding="utf-8") as f:
        json.dump(final, f, ensure_ascii=False, indent=2)

    lidl_n = sum(1 for x in final if x["super"] == "Lidl")
    dia_n = sum(1 for x in final if x["super"] == "DIA")
    print(f"\n✅ ofertas.json actualizado en {elapsed}s con {len(final)} ofertas (Lidl: {lidl_n}, DIA: {dia_n}).")
    for idx, o in enumerate(final[:10], 1):
        kg_txt = f" | {o['precioPorKg']:.2f}€/kg" if o.get("precioPorKg") else ""
        print(f"  {idx:2d}. [-{o['descuentoPct']:2d}%] [{o['super']}] {o['producto']} -> {o['precioSocio']:.2f}€{kg_txt}")


if __name__ == "__main__":
    main()
