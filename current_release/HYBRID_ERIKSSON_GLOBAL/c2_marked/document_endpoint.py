from pathlib import Path
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[key]="3"
home=Path(__file__).resolve().parents[1]
def change(file,body,replace=()):
    path=home/file
    old=path.read_text("utf-8-sig")
    for before,after in replace:old=old.replace(before,after)
    if body not in old:
        first,rest=old.split("\n",1)
        old=first+"\n\n"+body+"\n"+rest
    path.write_text(old,encoding="utf-8")
refs="[Demostración Lean](margin/BandEndpoint.lean) · [Recibo congelado](margin/ENDPOINT_FREEZE.json) · [Reconstrucción independiente](margin/endpoint_replay.json)"
statement=r"Para todo grafo simple finito libre de triángulos y todo peso en su símplex, $\beta<49/2000-2^{-40}=3367254359939/137438953472000$. El nuevo corolario especializa el intervalo cerrado ya documentado en el manuscrito de la suite. Conserva las tres entradas publicadas de corte de Balogh, Clemen y Lidický. Lean 4.21 verificó el extremo. El replay reconstruyó 189 y 98.886 hojas, las 19 máscaras y 831 pares de hashes fuente/objeto. "+refs
change("DASHBOARD.md","**Mejor cota universal registrada.** "+statement,[(r"La suite conserva la mejor cota universal del proyecto.","El corolario del extremo de la banda usa el bosque de la suite."),(r"| Suite científica congelada | $\beta<49/2000-2^{-7000000}$ |",r"| Enunciado principal de la suite científica congelada | $\beta<49/2000-2^{-7000000}$ |"+"\n"+r"| Extremo de la banda en Lean 4.21 | $\beta<49/2000-2^{-40}$ |")])
change("CERTIFIED_RESULTS.md","## Extremo universal del bosque archivado\n\n"+statement+"\n\nLa auditoría de axiomas registra el uso heredado de "+r"\(\texttt{Lean.ofReduceBool}\)"+" en las decisiones nativas del archivo. El certificado híbrido de orden ocho tiene su propio umbral y sus propios insumos.",[(r"La cota universal más fuerte del proyecto sigue siendo $\beta<49/2000-2^{-7000000}$.","El artículo principal enunció la cota con exponente 7.000.000.")])
change("RESEARCH_LOG.md","## Ciclo 2 · Extremo de la banda y compatibilidad de las proyecciones\n\n"+statement+"\n\nAl mantener el color de seis muestras dentro de cada tipo de orden ocho se obtuvieron 49.849 tipos. Cuatro pares de marginales racionalizadas compatibles en los 38 tipos incoloros fallan la condición de extensión coloreada. Para el par del origen 43 la discrepancia de soporte es 8567318993/35000000000. El contraste sólo cuantifica lo que debe cambiar esa distribución. [Contrato y datos](c2_marked/CONTRACT.md) · [Par del origen 43](c2_marked/support_43.json)\n\nSe revisaron las fichas públicas de Eriksson del 3 y el 4 de diciembre de 2026. [Primer trabajo](https://airr.science/papers/ARR-2026-23V2TB4BYA9GZBG2/) · [Segundo trabajo](https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/versions/v1/)")
change("NOVELTY_AUDIT.md","**Procedencia del extremo universal.** El manuscrito ya indicaba cobertura uniforme en el intervalo cerrado. La contribución aquí es enlazar las dos raíces al extremo inferior con el mismo parámetro, compilar el enunciado estricto y registrar su comparación con el teorema principal publicado. "+refs)
change("OPEN_OBLIGATIONS.md","**Desde el extremo universal.** Queda por certificar un umbral estrictamente menor que 49/2000 − 2⁻⁴⁰. Ensayar el bosque fuera de su banda exige reproducir dominios y holguras de cada familia para el nuevo parámetro. Para 489/20000, el descarte de una pareja racional por incompatibilidad de marcas exige todavía un dual uniforme sobre el dominio completo de la hoja. [Contrato](c2_marked/CONTRACT.md) · [Frontera](regional/frontier.json)")
change("NO_GO.md","**Proyección incolora común como prueba de compatibilidad.** Cuatro pares racionales coinciden en los 38 tipos incoloros y violan una condición necesaria de extensión a una ley común de ocho muestras coloreadas. En el origen 43 la ley de ocho exige probabilidad positiva en tipos coloreados de seis declarados ausentes. Interpretar la coincidencia incolora como realizabilidad queda descartado. [Separador exacto](c2_marked/support_43.json)")

