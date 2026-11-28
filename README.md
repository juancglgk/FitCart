# FitCart

Trae ofertas de los supermercados, gestiona plan de entrenamientos y te ayuda con recetas. 

## Estructura del proyecto

- `data/` (o carpeta donde estén): archivos `.json` con los datos actualizados.
- `scripts/`: código encargado de generar o actualizar los archivos `.json`.
- `.github/workflows/update-json.yml`: automatización que actualiza los datos periódicamente.

## Actualización automática

Los archivos JSON se actualizan de forma automática mediante **GitHub Actions** sin necesidad de subirlos manualmente. También puedes lanzar una actualización en cualquier momento desde la pestaña **Actions** del repositorio.

## Uso local

1. Clona el repositorio:
   ```bash
   git clone [https://github.com/juancglgk/FitCart.git](https://github.com/juancglgk/FitCart.git)
