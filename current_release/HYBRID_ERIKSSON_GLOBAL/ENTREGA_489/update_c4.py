import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import json,sys,hashlib
D=Path(__file__).resolve().parent;H=D.parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def get(p):return json.loads(p.read_bytes())
def announce(b):
    b=F(b);key=str(b).replace("/","d");manifest=D/("global_"+key)/"FREEZE.json";m=get(manifest)
    dec=f"{float(b):.5f}".rstrip("0").replace(".",",");rep="RESULTADO_"+key+".md";rel=manifest.relative_to(H).as_posix()
    name="β < "+str(b)+" = "+dec
    lines=[f"# Cota universal estricta {b}","",f"Para todo grafo finito simple libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima de una mitad física satisface **{name}**. La energía cuenta cada arista una vez.","",
    "Un supuesto contraejemplo tendría todos sus cortes de coste interno mayor que 1/25. Esto se deduce del teorema del corte barato porque el umbral excede 3/125." if b>F(3,125) else "El descuento estricto probado para el corte barato implica que un supuesto contraejemplo tendría todos sus cortes de coste interno mayor que 1/25.",
    "Las dos colas de densidad de Balogh, Clemen y Lidický sitúan su densidad dirigida en (1243/5000,3197/10000). En cada uno de los intervalos cerrados de la tabla, el promedio de desigualdades físicas con multiplicadores no negativos tendría que ser no negativo. La ley de ocho muestras independientes del mismo grafo es una distribución de probabilidad sobre 410 tipos y todos los precios de esa combinación son estrictamente negativos. Esto da la contradicción. [Reducción a pesos reales](../margin/closure489/PrintedBCL.lean) · [Artículo sobre cortes](https://arxiv.org/abs/2103.14179)","","| Extremo inferior | Extremo superior | Sumandos | Mayor precio, aproximación |","|---:|---:|---:|---:|"]
    for s in m["bins"]:lines.append(f"| {s['l']} | {s['h']} | {s['terms']} | {float(F(s['maximum'])):.10g} |")
    lines+=["",f"Se cotejaron {m['independently_compared']} fracciones con los recuentos independientes. Las filas cut_R usan además el apartado 1.2(a) de Balogh, Clemen y Lidický en el subgrafo residual de cada arista, con coste interno a lo sumo 2·w(R)²/47. Los apartados 1.2(b,c) intervienen en las dos colas de densidad. El certificado utiliza la enumeración y parte de las compras de Lluis Eriksson, las compras en el antivecindario y las nuevas compras condicionadas y restricciones de densidad. Cada fila se puede identificar por su etiqueta en el dual de su intervalo. [Certificados, máximos exactos y SHA-256](global_{key}/FREEZE.json) · [Verificación independiente](../c2_marked/verify_c4_slab.py) · [Licencia MIT](ERIKSSON_MIT_LICENSE)","",
    "Lean 4.21 comprueba los signos de las tablas depositadas, el cálculo con muestras independientes y los cuadrados de banderas con peso de densidad. Parte de la identificación entre las compras físicas y las tablas se verifica mediante programas racionales externos al núcleo de Lean. [Cálculo con raíces](../c2_global/finite_lift/RootedIID.lean) · [Localización de cuadrados](../c2_marked/DensityLocalizer.lean) · [Obligaciones](../OPEN_OBLIGATIONS.md)",""]
    if b==F(2397,100000):lines+=["La rama de coste mínimo ≤ 1/25 se excluye al mismo umbral mediante una compra anclada y un segundo corte cuya raíz se muestrea con probabilidad proporcional al grado. Las dos mallas racionales verificaron 8.892 y 19.440 rectángulos. La cota del operador 4/27 y la compra anclada están en Lean. [Demostración física](../c2_physical/next/cheap_improve/CHEAP_IMPROVED.md) · [Recibo de la rama barata](../c2_physical/next/cheap_improve/freeze_2397.json) · [Cota del operador](../c2_physical/next/cheap_improve/DiscountOperator.lean)",""]
    (D/rep).write_text("\n".join(lines),"utf8")
    top=f"**Mejor cota universal demostrada: {name}.** Los {len(m['bins'])} intervalos cubren la banda de densidad y el segundo recuento reproduce {m['independently_compared']} precios racionales. La formalización Lean del enlace completo entre el grafo y las tablas sigue pendiente. [Demostración](ENTREGA_489/{rep}) · [Certificados congelados]({rel})"
    def replace_section(f,marker,content):
        p=H/f;s=p.read_text("utf8");a="<!-- "+marker+" -->";e="<!-- fin "+marker+" -->"
        if a in s:s=s[:s.index(a)]+s[s.index(e)+len(e):].lstrip("\n")
        first,rest=s.split("\n",1)
        p.write_text(first+"\n\n"+a+"\n"+content+"\n"+e+"\n\n"+rest.lstrip("\n"),"utf8")
    for f in ("CERTIFIED_RESULTS.md","DASHBOARD.md"):
        p=H/f;s=p.read_text("utf8")
        if "<!-- c4 -->" not in s:
            parts=s.split("\n\n",2)
            if len(parts)==3 and ("243/10000" in parts[1] or "0,0243" in parts[1]):p.write_text(parts[0]+"\n\n"+parts[2],"utf8")
        replace_section(f,"c4",top)
    replace_section("RESEARCH_LOG.md","c4-"+key,top)
    replace_section("OPEN_OBLIGATIONS.md","c4","El siguiente umbral se estudia con segmentación por densidad, reglas de cuotas fraccionarias y cuadrados con dos muestras independientes. La aceptación requiere el recuento íntegro de cada segmento. Sigue abierto el enlace Lean entre los precios físicos y la clasificación completa. [Contrato](c2_marked/DENSITY_SOS.md)")
    replace_section("NOVELTY_AUDIT.md","c4","El paso nuevo combina una compra con cuota interior por firma y localización de cuadrados de banderas mediante una densidad disjunta. La comparación exhaustiva separa una distribución que admite las 1.048.576 políticas binarias del funcional fijado. El método de Eriksson aporta su enumeración y compras originales. [Ensayo exhaustivo](c2_physical/next/fractional/RESULTS.md) · [Recuento independiente de cuadrados](c2_marked/local_gram_independent.json)")
    replace_section("NO_GO.md","c4","A 3/125, el maestro C3 de banda entera dejó un máximo positivo. La ley concreta viola un cuadrado ponderado por la densidad y una compra cúbica con cuota interior. Las 35 configuraciones probadas sobre el matching no dieron mejora, y en los ensayos de las dos biparticiones el producto ensayado permaneció positivo. El objetivo universal sigue abierto en este escalón. [Distribución de C3](c2_global/ratchet/c3w240c.json) · [Productos de cortes ortogonales](c2_physical/next/fractional/orth_c3w240c_primal.json)")
    sel=[x for x in [H/"ENTREGA_489/COVERAGE_489.json",H/"ENTREGA_489/global_243d10000/FREEZE.json",manifest,H/"margin/closure489/cheap_freeze.json",H/"c2_marked/local_gram_independent.json",H/"c2_physical/next/fractional/fractional_cubic_exact.json",H/"c2_marked/DensityLocalizer.log"] if x.is_file()]
    folder=H/("CYCLE4_"+key+"_RECEIPT.json")
    record=dict(universal_strict=str(b),graph_to_lean="partial",proof_files={p.relative_to(H).as_posix():sha(p) for p in sel},lean_modules_compiled=[x for x in m["lean_modules"] if (D/(x+".olean")).is_file()],proof_of_one_fiftieth=False)
    folder.write_text(json.dumps(record,indent=2),"utf8");print(str(b),sha(folder))
if __name__=="__main__":announce(sys.argv[1])
