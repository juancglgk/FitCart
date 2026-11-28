#!/usr/bin/env python3
"""
FitCart España — Scraper Automático Multi-Folleto (Lidl ES + DIA ES) v3
- Extrae TODOS los folletos activos de alimentación a la vez (semanal, Navidad, Black Friday, etc.)
- Corrige el bug de descuentos falsos (nunca compara el precio del envase con el €/kg)
- Genera ofertas.json ordenado por % de descuento real verificado
"""

import asyncio
import json
import os
import re
import time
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
MODELO_PREFERIDO = os.environ.get("GROQ_MODEL", "llama-3.3-70b")
PAUSA_ENTRE_PAGINAS_SEG = int(os.environ.get("PAUSA_PAGINAS_SEG", "5"))
URL_TIENDA_DIA = os.environ.get(
    "URL_TIENDA_DIA",
    "https://www.dia.es/tiendas/buscador-folletos/madrid/madrid/28017/9870",
)
MAX_FOLLETOS_POR_SUPER = int(os.environ.get("MAX_FOLLETOS_POR_SUPER", "4"))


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


def extraer_gramos_envase(nombre: str):
    """Detecta si el nombre del producto indica un peso/volumen pequeño (ej. 150 g, 250 ml)."""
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
    """
    Evita el bug clásico de comparar precio del envase con el precio por kg/L.
    Devuelve (precio_normal, precio_oferta, precio_por_kg, descuento_pct, ahorro).
    """
    p_base = limpiar_precio(precio_raw)
    p_socio = limpiar_precio(precio_socio_raw)
    p_ant = limpiar_precio(precio_anterior_raw)
    p_kg = limpiar_precio(precio_kg_raw)
    dto_exp = limpiar_entero(dto_explicito_raw)

    if dto_exp is not None and not (3 <= dto_exp <= 70):
        dto_exp = None

    # Corrección de OCR que junta céntimos (ej. 349 -> 3.49)
    if p_base > 120:
        p_base = round(p_base / 100, 2)
    if p_socio > 120:
        p_socio = round(p_socio / 100, 2)
    if p_ant > 120:
        p_ant = round(p_ant / 100, 2)

    # Determinar el precio final que paga el cliente por la unidad/envase
    candidatos_validos = [x for x in [p_socio, p_base] if x > 0]
    if not candidatos_validos:
        return 0.0, 0.0, (round(p_kg, 2) if p_kg > 0 else None), 0, 0.0

    p_final = min(candidatos_validos)
    p_ref = p_ant if p_ant > p_final else (max(candidatos_validos) if len(candidatos_validos) > 1 else p_final)

    # 1. Si p_ref coincide prácticamente con precioPorKg (±6%), NO es un precio anterior real
    if p_kg > 0 and p_ref > p_final:
        if abs(p_ref - p_kg) / max(p_kg, 0.01) <= 0.06:
            p_ref = p_final

    # 2. Detectar si p_ref es realmente el €/kg calculado a partir de los gramos del envase
    gramos = extraer_gramos_envase(nombre)
    if gramos and p_ref > p_final and unidad.lower() not in ("kg", "l", "litro"):
        precio_kg_estimado = p_final * (1000.0 / gramos)
        if abs(p_ref - precio_kg_estimado) / max(precio_kg_estimado, 0.01) <= 0.15:
            if p_kg <= 0:
                p_kg = round(p_ref, 2)
            p_ref = p_final

    # 3. Si el descuento implícito es >= 65% sin badge explícito que lo confirme, es casi seguro €/kg
    if p_ref > p_final:
        dto_calc = int(round(((p_ref - p_final) / p_ref) * 100))
        if dto_calc >= 65:
            if dto_exp and abs(dto_calc - dto_exp) <= 5:
                pass
            else:
                if p_kg <= 0 and p_ref >= p_final * 2.5:
                    p_kg = round(p_ref, 2)
                p_ref = p_final

    # 4. Si no hay p_ref válido pero sí hay un % de descuento explícito impreso (ej. "-25%")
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


def elegir_modelo_groq(client: Groq, preferido: str = "llama-3.3-70b") -> str:
    modelos = [
        m.id
        for m in client.models.list().data
        if not any(x in m.id.lower() for x in ["whisper", "guard", "tts", "orpheus", "playai", "gpt-oss", "r1"])
    ]
    prioridad = [preferido, "llama-3.3-70b", "llama-3.1-8b", "llama", "gemma"]
    for pref in prioridad:
        for m in modelos:
            if pref in m.lower():
                return m
    return modelos[0]


def ordenar_ofertas(ofertas: list) -> list:
    return sorted(
        ofertas,
        key=lambda x: (x.get("descuentoPct", 0), x.get("ahorro", 0.0), -x.get("precioSocio", 0.0)),
        reverse=True,
    )


def deduplicar_ofertas(ofertas: list) -> list:
    """Si un producto sale en dos folletos activos del mismo súper, conserva el más barato / mayor dto."""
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
    leer_todo: bool = True,
    max_paginas: int = 80,
) -> list:
    total_pags = len(doc) if leer_todo else min(max_paginas, len(doc))
    print(f"[{supermercado}] '{folleto_nombre}' ({len(doc)} págs) -> procesando {total_pags} págs...")

    client = Groq(api_key=api_key)
    modelo = elegir_modelo_groq(client, MODELO_PREFERIDO)
    nombre_socio = "Lidl Plus" if supermercado == "Lidl" else "Club DIA"
    resultados = []

    for i in range(total_pags):
        texto_nativo = doc[i].get_text().strip()
        if len(texto_nativo) > 350:
            txt = texto_nativo
        else:
            pix = doc[i].get_pixmap(dpi=180)
            img = Image.frombytes("RGB", [pix.width, pix.height], pix.samples)
            txt = pytesseract.image_to_string(img, lang="spa", config="--psm 6")

        if len(txt.strip()) < 50:
            continue

        prompt = f"""Eres un extractor EXACTO de precios de folletos de supermercado en España.
Extrae TODOS los productos de alimentación y bebidas de esta página {i+1} del folleto "{folleto_nombre}" de {supermercado} España.

REGLAS CRÍTICAS ANTI-ERROR (MUY IMPORTANTE):
1. NUNCA confundas el precio por kilo/litro ("13,27 €/kg", "el kg sale a...") con el precio anterior del producto.
   - "precio": precio de venta del envase/unidad que paga el cliente (o precio normal sin {nombre_socio} del MISMO envase).
   - "precioSocio": precio final rebajado o con {nombre_socio} del MISMO envase. Si no hay rebaja ni precio socio, pon el mismo número que en "precio".
   - "precioAnterior": SOLO rellénalo si aparece explícitamente un precio tachado/anterior ("antes X €") del MISMO envase/unidad. Si el folleto NO muestra precio anterior y solo muestra el precio por kg, pon null en "precioAnterior".
   - "precioPorKg": si aparece el precio de referencia por kilo o litro (ej. "13,27 €/kg"), pon ese número aquí (13.27). Si no aparece, pon null.
   - "descuentoExplicito": si aparece un sello de descuento explícito (ej. "-25%", "-30%"), pon el entero (25). Si es "2ª ud al 50%" pon 25. Si no aparece, pon null.
2. Usa PUNTO decimal (ej: 2.49). Si el OCR unió céntimos (ej: "249 €"), corrígelo a 2.49.
3. Ignora droguería, limpieza, ropa, bazar, herramientas, mascotas o juguetes. Si no hay comida, devuelve {{"ofertas": []}}.
4. "tag" SOLO puede ser: "proteina", "carbo", "verdura", "lacteo", "otro".
5. Devuelve EXCLUSIVAMENTE JSON válido:
{{"ofertas": [{{"producto": "Nombre + marca + peso/formato", "precio": 2.49, "precioSocio": 1.99, "precioAnterior": 2.49, "precioPorKg": 13.27, "descuentoExplicito": 20, "unidad": "pack", "tag": "proteina", "validez": "{validez_defecto}"}}]}}

Texto página {i+1}:
{txt[:7000]}"""

        res = ""
        for _ in range(3):
            try:
                print(f"   [{supermercado} | {folleto_nombre[:22]}] Pág {i+1}/{total_pags}...")
                kwargs = dict(
                    model=modelo,
                    messages=[{"role": "user", "content": prompt}],
                    temperature=0.05,
                    max_tokens=2048,
                )
                try:
                    res = client.chat.completions.create(
                        **kwargs, response_format={"type": "json_object"}
                    ).choices[0].message.content or ""
                except Exception:
                    res = client.chat.completions.create(**kwargs).choices[0].message.content or ""
                break
            except RateLimitError:
                print("   ⏳ Cuota temporal Groq. Esperando 35s...")
                time.sleep(35)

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
                }
            )

        if i < total_pags - 1:
            time.sleep(PAUSA_ENTRE_PAGINAS_SEG)

    return deduplicar_ofertas(resultados)


def fecha_en_rango(f_ini_str: str, f_fin_str: str) -> bool:
    """Devuelve True si el folleto está activo hoy o empieza en los próximos 2 días."""
    hoy = date.today()
    try:
        ini = date.fromisoformat(f_ini_str[:10]) if f_ini_str else hoy - timedelta(days=1)
        fin = date.fromisoformat(f_fin_str[:10]) if f_fin_str else hoy + timedelta(days=7)
        return (ini <= hoy + timedelta(days=2)) and (fin >= hoy)
    except Exception:
        return True


def obtener_folletos_lidl_es() -> list:
    """Devuelve TODOS los folletos activos de alimentación de Lidl ES (semanal, Navidad, Black Friday, etc.)."""
    session = cffi_requests.Session(impersonate="chrome124")
    url_overview = "https://endpoints.leaflets.schwarz/v4/overview?client_locale=lidl/es-ES"
    print("[Lidl] Consultando TODOS los folletos activos en API Schwarz...")
    resp = session.get(url_overview, timeout=25)
    resp.raise_for_status()
    data = resp.json()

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
    evitar = ["bazar", "moda", "hogar", "jardín", "jardin", "parkside", "crivit", "juguete", "bricolaje", "textil", "esmara"]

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
            f_ini = str(flyer_obj.get("startDate") or flyer_obj.get("validFrom") or "")[:10]
            f_fin = str(flyer_obj.get("endDate") or flyer_obj.get("validTo") or "")[:10]

            if not fecha_en_rango(f_ini, f_fin):
                continue

            pdf_url = flyer_obj.get("hiResPdfUrl") or flyer_obj.get("pdfUrl")
            if not pdf_url:
                continue

            validez = f"Del {f_ini} al {f_fin}" if (f_ini and f_fin) else "Folleto activo Lidl"
            print(f"[Lidl] Descargando folleto activo: '{titulo}' ({validez})...")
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
                    if pdf_url in pdfs_vistos or any(b in pdf_url.lower() for b in ["bbll", "bases", "empleo", "privacidad"]):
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
    validez = "Folleto activo DIA"

    async with async_playwright() as p:
        browser = await p.chromium.launch(headless=True)
        context = await browser.new_context(
            user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
            accept_downloads=True,
        )
        page = await context.new_page()
        await page.goto(url_tienda, wait_until="networkidle", timeout=35000)
        await page.wait_for_timeout(2000)

        for sel in ["button:has-text('Aceptar')", "button#onetrust-accept-btn-handler"]:
            try:
                btn = page.locator(sel).first
                if await btn.is_visible(timeout=1500):
                    await btn.click()
                    await page.wait_for_timeout(600)
            except Exception:
                pass

        texto_pag = await page.inner_text("body")
        m_fecha = re.search(
            r"(Del\s+\d{1,2}\s+[a-zA-Z]+\s+al\s+\d{1,2}\s+[a-zA-Z]+|Válido\s+del\s+[^\n]{5,35})",
            texto_pag,
            re.IGNORECASE,
        )
        if m_fecha:
            validez = m_fecha.group(1).strip()

        hrefs = await page.eval_on_selector_all(
            "a",
            "els => els.map(e => ({href: e.href || '', text: (e.innerText || '').trim()}))",
        )
        for x in hrefs:
            href = x["href"]
            if (
                href.startswith("http")
                and href not in vistos
                and any(k in href.lower() for k in [".pdf", "folletosdia", "folleto-pdf"])
                and not any(bad in href.lower() for bad in ["bbll", "bases", "privacidad", "empleo"])
            ):
                vistos.add(href)
                try:
                    api_resp = await context.request.get(href, headers={"Referer": url_tienda})
                    if api_resp.status == 200:
                        body = await api_resp.body()
                        if body[:4] == b"%PDF":
                            nombre = x["text"][:40] if x["text"] else f"Folleto DIA #{len(folletos)+1}"
                            folletos.append((nombre, validez, body))
                            if len(folletos) >= MAX_FOLLETOS_POR_SUPER:
                                break
                except Exception:
                    pass

        await browser.close()
    return folletos


def main():
    api_key = os.environ.get("GROQ_API_KEY", "").strip()
    if not api_key:
        raise RuntimeError("Falta la variable de entorno GROQ_API_KEY.")

    todas_ofertas = []

    # 1. Lidl ES (todos los folletos activos de comida)
    try:
        folletos_lidl = obtener_folletos_lidl_es()
        print(f"[Lidl] Total folletos activos detectados: {len(folletos_lidl)}")
        for titulo, validez, pdf_bytes in folletos_lidl:
            doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
            ofertas = procesar_pdf_con_groq(doc, "Lidl", api_key, folleto_nombre=titulo, validez_defecto=validez)
            todas_ofertas.extend(ofertas)
    except Exception as e:
        print(f"⚠️ Error extrayendo Lidl: {e}")

    # 2. DIA ES (todos los folletos activos de comida)
    try:
        folletos_dia = obtener_folletos_dia_http(URL_TIENDA_DIA)
        if not folletos_dia:
            folletos_dia = asyncio.run(obtener_folletos_dia_playwright(URL_TIENDA_DIA))
        print(f"[DIA] Total folletos activos detectados: {len(folletos_dia)}")
        for titulo, validez, pdf_bytes in folletos_dia:
            doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
            ofertas = procesar_pdf_con_groq(doc, "DIA", api_key, folleto_nombre=titulo, validez_defecto=validez)
            todas_ofertas.extend(ofertas)
    except Exception as e:
        print(f"⚠️ Error extrayendo DIA: {e}")

    final = deduplicar_ofertas(todas_ofertas)
    for idx, o in enumerate(final, 1):
        o["id"] = f"ES_{o['super']}_{idx}"

    if not final:
        print("⚠️ No se extrajeron ofertas nuevas; se mantiene el ofertas.json previo.")
        return

    with open("ofertas.json", "w", encoding="utf-8") as f:
        json.dump(final, f, ensure_ascii=False, indent=2)

    print(f"\n✅ ofertas.json actualizado con {len(final)} ofertas verificadas.")
    for idx, o in enumerate(final[:10], 1):
        kg_txt = f" | {o['precioPorKg']:.2f}€/kg" if o.get("precioPorKg") else ""
        print(f"  {idx:2d}. [-{o['descuentoPct']:2d}%] [{o['super']}] {o['producto']} -> {o['precioSocio']:.2f}€{kg_txt}")


if __name__ == "__main__":
    main()
