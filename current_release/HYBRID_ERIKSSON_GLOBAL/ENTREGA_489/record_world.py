"""Publish internally the validated density chain and its actual dependencies, retaining the archives."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,sys
from collections import Counter
H=Path(__file__).resolve().parents[1];D=H/"ENTREGA_489"
def read(path):return json.loads(path.read_bytes())
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def replace(doc,mark,msg):
    p=H/doc;s=p.read_text("utf8");a="<!-- "+mark+" -->";z="<!-- end"+mark+" -->"
    if a in s:s=s[:s.index(a)]+s[s.index(z)+len(z):]
    first,rest=s.split("\n",1)
    p.write_text(first+"\n\n"+a+"\n"+msg+"\n"+z+"\n\n"+rest.lstrip(),"utf8")
def record(b,seal_only=False):
    key=str(b).replace("/","d");manifest=D/("world_"+key)/"FREEZE.json";m=read(manifest)
    assert not m["holes"] and all(sha(manifest.parent/name)==val for name,val in m["files"].items())
    for name,val in m["dependencies"].items():
        frozen=manifest.parent/"dependencies"/name
        if not frozen.exists():
            assert sha(H/name)==val,name
            frozen.parent.mkdir(parents=True,exist_ok=True);frozen.write_bytes((H/name).read_bytes())
        assert sha(frozen)==val,name
    if seal_only:return
    mods=m["lean_modules"];compiled=[n for n in mods if (D/(n+".olean")).is_file()]
    families=Counter();active=0
    for r in m["bins"]:
        v=read(H/r["proof"]);active+=len(v["active_rows"])
        for lab,wt in v["active_rows"]:families[lab[0].split("_")[0]]+=1
    price=str(float(b)).replace(".",",");rep="RESULTADO_MUNDIAL_"+key+".md"
    report=[f"# Cota universal estricta {b}","",f"Para cualquier grafo finito simple libre de triángulos con pesos reales no negativos de suma uno, la energía mínima de una mitad física cumple **β < {b} = {price}**. La energía cuenta cada arista una vez. Una mitad asigna a cada vértice una masa entre cero y su peso, con suma 1/2.","",
    f"Supongamos β≥{b}. El perfil proporcional w/2 cuesta ρ/8 y Mantel da ρ≤1/2. Esto sitúa la densidad dirigida en [{8*b},1/2]. Cada fila de la tabla certifica una contradicción bajo β≥s con s≤{b}. Se aplica al mismo grafo físico en todo el intervalo indicado. El primer intervalo puede prolongarse por debajo de la densidad mínima necesaria.","",
    "El lema físico de piso de corte a 239/10000 se aplica porque una violación del umbral propuesto implica β≥239/10000. Cada corte del grafo tiene coste superior a 198749/5000000. Esto habilita las filas de mínimo corte y, en el antivecindario común de una arista, la combinación con el teorema publicado de Balogh, Clemen y Lidický. Las dos colas también están cubiertas por programas racionales. [Piso físico desde el grafo](../margin/closure489/Floor2390.lean) · [Mayorantes residuales](../c2_marked/RESIDUAL_LINES.md) · [Artículo sobre el corte máximo](https://arxiv.org/abs/2103.14179)","",
    "| Densidad dirigida | Umbral de las filas | Sumandos | Mayor precio, aproximación |","|---|---|---:|---:|"]
    if b<F(239,10000):
        j=next(i for i,s in enumerate(report) if s.startswith("El lema físico de piso"))
        report[j]="Cada combinación que usa el coste mínimo se aplica con el piso, el umbral y la banda de densidad consignados para ese tramo. Los pisos uniformes se deducen de las compras de dos raíces; los pisos regionales utilizan además la minimalidad del corte bajo un cambio de orilla. De β≥"+str(b)+" se deduce β≥s para cada umbral s de la tabla. El teorema publicado de Balogh, Clemen y Lidický interviene también sobre el antivecindario de una arista cuando se usa su mayorante residual. [Pisos uniformes](../margin/closure489/UNIFORM_CUT_FLOORS.md) · [Instancias inferiores](../c2_marked/intermediate_floors.json) · [BCL](https://arxiv.org/abs/2103.14179)"
    for r in m["bins"]:report.append(f"| [{r['lo']}, {r['hi']}] | {r['source_b']} | {r['terms']} | {float(F(r['maximum'])):.9g} |")
    if any(v["floor"] and F(v["floor"])>F(198749,5000000) for v in m["bins"]):
        used=sorted({F(v["floor"]) for v in m["bins"] if v["floor"] and F(v["floor"])>F(198749,5000000)})
        report+=["","Los intervalos centrales indicados en el manifiesto usan también los pisos "+", ".join(map(str,used))+". El lema de dos raíces con una cota superior para la densidad da estos pisos mediante dos subdivisiones racionales independientes que cubren el continuo. [Derivación](../c2_physical/next/cheap_improve/DENSITY_PROOFS.md) · [Recibos por dominio usados en esta entrega](world_"+key+"/FREEZE.json)"]
    anchors={}
    for r in m["bins"]:
        for label,_ in read(H/r["proof"])["active_rows"]:
            if label[0].startswith("LIFT4_"):
                anchors.setdefault(label[0][6:],set()).add((r["lo"],r["hi"]))
    for seal,domains in anchors.items():
        name="c4_master/anchors/"+seal+".json";a=read(H/name)
        assert sha(H/name)==seal
        bounds=", ".join(a["bounds"]);vals=", ".join(map(str,a["contrast"]))
        uses=", ".join("["+l+", "+h+"]" for l,h in sorted(domains,key=lambda p:F(p[0])))
        report+=["",f"El estadístico de cuatro vértices con valores ({vals}) tiene su media Z estrictamente entre los extremos ({bounds}) si β≥{a['b']}, ρ∈[{a['lo']},{a['hi']}] y todos los cortes cuestan al menos {a['I']}. Dos duales auxiliares independientes del producto prueban sus extremos. Dos muestras iid de cuatro posiciones convierten el intervalo en la desigualdad (Z−L)(U−Z)≥0. La tabla la aplica en {uses}, donde se comprueban las tres hipótesis. [Certificados de los extremos](../{name}) · [Identidad en Lean](../c2_marked/BootstrapFour.lean)"]
    report+=["",f"Para cada tramo, el precio esperado por un grafo admisible es una suma de desigualdades físicas con multiplicadores positivos. Al muestrear ocho vértices con reemplazo la misma esperanza es un promedio de los 410 precios tabulados. Los {m['comparisons']} signos son estrictamente negativos. Los programas independientes reprodujeron las fracciones. Los vértices físicos repetidos se admiten en las ocho posiciones. [Datos y hashes](world_{key}/FREEZE.json) · [Enumeración formal de los 410 tipos](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)","",
    f"En la cadena elegida aparecen {families['RC4']} cuadrados con un corte binario condicionado por cuatro raíces y {families['FRC4']} con cuotas fraccionarias. Un ensayo independiente comprueba que una cuota interior separa una de las marginales para la cual todos los cortes binarios de esa misma dirección tienen precio positivo. La necesidad de cada familia para obtener la cota se estudia por ablación. [Precio con cuota](../c2_marked/FRACTIONAL_ROOTED_CUTS.md) · [Controles físicos y recuento de 11.070 coeficientes](../c4_master/fractional_root_gate.json)","",
    f"Lean 4.21 ha compilado {len(compiled)} de los {len(mods)} módulos de signos de esta entrega. Compila también la positividad de las nuevas compras condicionadas y el catálogo de ocho posiciones. El enlace completo en Lean entre las construcciones físicas, los conteos de todas las filas y la cota universal permanece abierto. El núcleo de conteo original y las compras de Lluis Eriksson se reutilizan con licencia MIT. [Compras formales](../c2_marked/FractionalRootedSquare.lean) · [Licencia](ERIKSSON_MIT_LICENSE) · [Repositorio de Eriksson](https://github.com/lluiseriksson/erdos128-matching-intersection)",""]
    (D/rep).write_text("\n".join(report),"utf8")
    top=f"**Mejor cota universal demostrada, β < {b} = {price}.** Los {len(m['bins'])} intervalos cubren todas las densidades posibles. Dos recuentos coinciden en los {m['comparisons']} precios racionales. La prueba utiliza las compras de Eriksson y el teorema de cortes de Balogh, Clemen y Lidický. El enlace íntegro en Lean permanece abierto. [Demostración](ENTREGA_489/{rep}) · [Certificados](ENTREGA_489/world_{key}/FREEZE.json)"
    for doc in ("DASHBOARD.md","CERTIFIED_RESULTS.md"):
        p=H/doc;s=p.read_text("utf8")
        if "<!-- c4 -->" in s:
            a=s.index("<!-- c4 -->");z=s.index("<!-- fin c4 -->",a)+len("<!-- fin c4 -->");s=s[:a]+s[z:];p.write_text(s,"utf8")
        replace(doc,"world_best",top)
    replace("RESEARCH_LOG.md","world_"+key,top)
    replace("NOVELTY_AUDIT.md","world_frc","Se combinó la división fraccionaria de una clase de firmas con el cuadrado de una esperanza condicionada a cuatro raíces. El mejor control binario para una dirección dio un precio positivo mientras una cuota interior hizo negativo el mismo precio. En el catálogo reproducido hay 11.070 comparaciones exactas. [Recibo](c4_master/fractional_root_gate.json)")
    replace("OPEN_OBLIGATIONS.md","world_now","La cobertura de "+str(b)+" queda depositada. Continúa el ataque a umbrales inferiores, incluido 19/800. Para Lean, la exhaustividad de los 410 tipos y la positividad física de los 360 cuadrados ordinarios ya compilan. Quedan la identificación formal de sus precios por permutación y la conexión física y tabular de las demás filas. [Manifiesto Lean](c2_global/finite_lift/kernel_manifest.json) · [Obligaciones del certificado](c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)")
    replace("NO_GO.md","world_central","El sistema escalar de varianza de dos raíces admite perfiles exactos en la banda central, incluso imponiendo la cota de densidad y varianza usadas en el primer intento. Su existencia limita ese sistema de desigualdades. Algunos intervalos sí admiten pisos más altos tras usar el coste de intercambio de un vértice. [Contraejemplos escalares](c2_physical/next/cheap_improve/central_obstructions.json) · [Piso físico hasta densidad 3/10](c2_physical/next/cheap_improve/paired_239d10000_1d25_3d10_0.json)")
    r=dict(target=str(b),manifest=sha(manifest),verified_prices=m["comparisons"],terms=active,families=dict(families),lean_modules_compiled=compiled,full_lean=False)
    (D/("world_"+key+"_receipt.json")).write_text(json.dumps(r,indent=2),"utf8");print(b,len(compiled),len(mods))
if __name__=="__main__":record(F(sys.argv[1]),"--seal-only" in sys.argv[2:])
