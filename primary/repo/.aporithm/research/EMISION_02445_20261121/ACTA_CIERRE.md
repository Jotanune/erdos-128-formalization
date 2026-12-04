# Acta de cierre operativo — `EMISION_02445_20261121`

- **Fecha:** 2026-11-21
- **Estado:** `CLOSED` (fase de emisión parcial completada sin incidencias de presupuesto: `ROOT[0]` **100% COMPLETA** y `ROOT[1]` al `52.01%` en checkpoint paralelo sin pérdidas `ckpt_root1.json`)
- **Objetivo permanente:** Erdős 128 a \(1/50\) (`MATHEMATICAL_GOAL_MET = FALSE`; `GOAL.md` intacto)

## Resultados sellados

1. **`ROOT[0]` (`x ∈ [1/3, 3/8] × [0,1] × [1/25, 2/47] × [0,1]`) para `T = 489/20000 = 0.02445`: 100% COMPLETA (`pending = 0`).**
   - Archivo: `cert_02445_root0.json` (`497,696` bytes, SHA-256 `f67971aeaa4c2a591da64b2aa850fabf61830908954cf149890d84b224653d0b`).
   - Tiempo total acumulado en 3 pasadas paralelas (12 núcleos): `44.251s` (`21.461s + 21.088s + 1.702s`, máximo por script `21.461s < 30s`).
   - Árbol exacto: `11,539` nodos, `5,770` hojas certificadas en `Fraction` exacto, `max_depth = 27`, balance de pila preorden verificado.

2. **`ROOT[1]` (`x ∈ [3/8, 23/50] × [0,1] × [1/25, 2/47] × [0,1]`) para `T = 489/20000 = 0.02445`: 52.01% completada en checkpoint paralelo exacto sin pérdidas.**
   - Diagnósticos y correcciones aplicadas durante la fase:
     - Relajación escalonada `(1e-5, 1e-4, 1.5e-3)` en fronteras de factibilidad `M1` (evita inflar `Btop` un 50% en cajas fronterizas).
     - Inclusión de `m_term_mid = min(0, 2*a_up - deg_cost) * m_mid / r_lo` en el filtro rápido de punto medio de `contrast` (eliminó el descenso espurio a profundidad 185).
     - Pesos físicos por gradiente `(4, 1, 4, 2)` en lugar de división por `root_w` (redujo hojas ~7x al dejar de sobre-dividir `i` 392x frente a `L`).
     - Reducción de `init_cells` exacto (`12 -> 4/6`) y poda de minorantes/modos redundantes.
   - Checkpoint exacto preservado: `ckpt_root1.json` (`820,929` bytes, SHA-256 `21c022871343b9eb4b22552973aa9f07640ce8deb968c9da2c0d7735d84b13c9`, `8,827` nodos, `4,314` hojas certificadas, `200` sub-cajas pendientes, `47.99%` volumen restante, `max_depth = 44`).

## Consumo operativo y huellas

- **Ledger:** `.aporithm/research/EMISION_02445_20261121/LEDGER.json`
- **Ejecuciones registradas:** `14 / 30`
- **Tiempo facturado / real:** `288s / 300s` (`280.90s` wall-clock; máximo por ejecución `< 22s`, cero timeouts, cero violaciones)
- **Cadena `head_sha256`:** `bb997cf7dd3f838d89f33e1a1b37f9772b410639aa2328d4288ee3e5cf89083a`
- **Generador:** `generador_02445.py` (`85,847` bytes, SHA-256 `33f5732b57c64530e062223542e5fc1bf3309de31776bf7a9efbf6ef619321db`)

## Alcance y transición

- `ROOT[0]` queda sellada como subárbol exacto; todavía **NO** se proclama cota global `489/20000` hasta completar `ROOT[1]`, ensamblar la cobertura global, verificar el 100% de las hojas con un verificador independiente en `Fraction` puro sin importar el generador ni `C0`–`C6`, y completar la auditoría adversarial independiente (`apor-audit`).
- Se autoriza la continuación inmediata `CIERRE_02445_20261121` retomando directamente `ckpt_root1.json` y `cert_02445_root0.json` sin repetir trabajo.
