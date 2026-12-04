"""Keep the internal release narrative tied to each certificate's actual interval and scalar inputs."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
p=Path(__file__).with_name("record_world.py")
s=p.read_text("utf8")
start=s.index('    if families["LIFT4"]:')
stop=s.index('    report+=[',s.index('Dos certificados auxiliares',start))
s=s[:start]+'''    anchors={}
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
'''+s[stop:]
s=s.replace("Continúa la cobertura de 239/10000 por densidades y el ataque a 19/800.","La cobertura de "+'"+str(b)+"'+" queda depositada. Continúa el ataque a umbrales inferiores, incluido 19/800.")
s=s.replace("[Derivación y recibos por dominio](../c2_physical/next/cheap_improve/DENSITY_PROOFS.md)","[Derivación](../c2_physical/next/cheap_improve/DENSITY_PROOFS.md) · [Recibos por dominio usados en esta entrega](world_"+'"+key+"'+'/FREEZE.json)')
p.write_text(s,"utf8")

