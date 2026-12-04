"""Report a complete two-case density proof from its frozen receipts."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from record_world import D,H,replace,read,sha
from fractions import Fraction as F
import sys,json
def record(b):
    key=str(b).replace("/","d");folder=D/("cases_"+key);manifest=folder/"FREEZE.json";m=read(manifest)
    assert not m["gaps"] and F(m["b"])==b and all(sha(folder/"snapshot"/p)==v for p,v in m["hashes"].items())
    covered=8*b;programs=[];rows=[]
    for r in m["covered"]:
        l,h,s=map(F,[r[k] for k in ("lo","hi","s")]);assert l<=covered<h and s<=b;covered=h
        if r["mask"] is None:assert [j["side"] for j in r["programs"]]==["all"]
        else:assert {j["side"] for j in r["programs"]}=={"lo","hi"}
        for pr in r["programs"]:
            src=read(folder/"snapshot"/pr["proof"]);ctr=read(folder/"snapshot"/pr["replay"])
            assert src["columns"]==ctr["columns"] and sha(folder/"snapshot"/pr["proof"])==ctr["dual_sha"]
            assert F(pr["maximum"])==max(map(F,src["columns"]))<0
            programs.append(pr)
        info="única" if r["mask"] is None else "dos ramas, pivote "+r["pivot"]+" y máscara "+str(r["mask"])
        means=", ".join(f"{float(F(p['maximum'])):.7g}" for p in r["programs"])
        rows.append(f"| [{l}, {h}] | {s} | {r['I']} | {info} | {means} |")
    assert covered==F(1,2) and len(programs)==m["programs"] and len(programs)*410==m["prices"]
    compiled=[p["module"] for p in programs if (D/(p["module"]+".olean")).is_file()]
    summed=len(m["covered"]);special=sum(r["mask"] is not None for r in m["covered"]);dec=str(float(b)).replace(".",",")
    report=[f"# Cota universal estricta {b}","",f"Para todo grafo simple finito libre de triángulos y todo vector de pesos reales no negativos de suma uno, la energía mínima β de una mitad física cumple **β < {b} = {dec}**. Se cuenta cada arista una vez. Una mitad asigna a cada sitio una masa entre cero y su peso, con suma total 1/2.","",
        f"Si β≥{b}, la mitad proporcional w/2 y Mantel implican {8*b}≤ρ≤1/2 para la densidad dirigida. En cada intervalo de la tabla, β≥{b} implica β≥s. Las cotas del coste de corte I se deducen bajo ese último umbral sobre el mismo grafo y la banda indicada. Las verificaciones racionales de ambos signos de la compra y sus dependencias se conservan en el depósito. [Pisos y comprobadores](cases_{key}/FREEZE.json) · [Teorema de Balogh, Clemen y Lidický](https://arxiv.org/abs/2103.14179)","",
        "Para un grafo fijo, ocho posiciones muestreadas con reemplazo inducen uno de los 410 tipos sin triángulos. La esperanza de la suma de filas físicas con pesos positivos es no negativa bajo las hipótesis del programa. La misma esperanza es un promedio de los precios de los 410 tipos. El recuento por permutaciones acredita un máximo estrictamente negativo para cada programa. [Enumeración de tipos y cuadrados](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md) · [Métodos de Lluis Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection) · [Licencia MIT](ERIKSSON_MIT_LICENSE)",""]
    if special:
        report+=["En los intervalos con dos ramas, z es la probabilidad de un conjunto S de tipos de cuatro posiciones. Un evento B de cuatro posiciones nuevas cumple E[1_S 1_B]=z P(B) en cualquier grafo fijo. Así, (z−t)P(B) es no negativo cuando z≥t y (t−z)P(B) es no negativo cuando z≤t. El umbral, S y la banda de densidad coinciden entre los dos programas. Las dos ramas incluyen la igualdad. Con máscara 26, S consiste en 2K₂, una arista con dos posiciones aisladas y P₄. [Prueba del caso occidental](../c2_marked/SCALAR_BRANCH.md) · [Eliminación en Lean](../c2_marked/FourCaseElimination.lean)",""]
    report+=["| Densidad dirigida | Umbral s | Piso del corte I | Programas | Mayores precios aproximados |","|---|---|---|---|---:|",*rows,"",
        f"La cobertura utiliza {summed} intervalos y {len(programs)} programas, con {m['prices']} precios racionales comprobados. El manifiesto custodia los valores exactos. Lean 4.21 ha compilado {len(compiled)} de los {len(programs)} módulos de signos, el principio de bifurcación y parte del enlace del muestreo físico al catálogo. La conexión integral en Lean del grafo a todas las filas sigue abierta. [Depósito congelado](cases_{key}/FREEZE.json)",""]
    fn="RESULTADO_MUNDIAL_"+key+".md";(D/fn).write_text("\n".join(report),"utf8")
    top=f"**Mejor cota universal demostrada, β < {b} = {dec}.** Los {len(programs)} programas cubren {summed} intervalos físicos de densidad, {special} por dos ramas. Hay {m['prices']} precios racionales cotejados. La formalización Lean del trayecto completo sigue abierta. [Prueba](ENTREGA_489/{fn}) · [Certificados](ENTREGA_489/cases_{key}/FREEZE.json)"
    for doc in ("DASHBOARD.md","CERTIFIED_RESULTS.md"):replace(doc,"world_best",top)
    replace("RESEARCH_LOG.md","cases_"+key,top)
    replace("OPEN_OBLIGATIONS.md","world_now",f"Congelado {b}. Se investigan los umbrales inferiores 119/5000 y 19/800. Siguen abiertos el objetivo universal 1/50 y el enlace formal completo de las familias físicas con los precios de permutación. [Manifiesto Lean](c2_global/finite_lift/kernel_manifest.json)")
    p=H/"DASHBOARD.md";s=p.read_text("utf8").replace("| 0,02385 y 0,02375 | Exploración por intervalos de densidad |",f"| {dec} | {summed} intervalos, {len(programs)} programas y {m['prices']} precios |\n| 0,0238 y 0,02375 | Exploración por intervalos de densidad |");p.write_text(s,"utf8")
    (D/("cases_"+key+"_receipt.json")).write_text(json.dumps(dict(b=str(b),hash=sha(manifest),bins=summed,programs=len(programs),comparisons=m["prices"],compiled=compiled,full_lean=False),indent=2),"utf8")
    print(b,len(programs),len(compiled),sha(manifest),flush=True)
if __name__=="__main__":record(F(sys.argv[1]))
