import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parents[1]
p=H/"margin/closure489/cheap_23999999_FREEZE.json"
assert hashlib.sha256(p.read_bytes()).hexdigest()=="d7401ea2c5c4bc7f118b3a08bb7ff8234195c09734c27621be142a2af3df5d04"
msg="**Mejor cota universal demostrada: β < 23999999/1000000000 = 0,023999999.** Los once intervalos cubren todo el dominio residual. Dos cálculos racionales independientes verificaron el descuento y el teorema Lean del corte barato cubre el extremo. Sigue pendiente la formalización Lean del enlace completo entre el grafo y todas las tablas. [Demostración](margin/closure489/BELOW_024.md) · [Recibo congelado](margin/closure489/cheap_23999999_FREEZE.json) · [Entrega de 3/125](ENTREGA_489/RESULTADO_3d125.md)"
for f in ("DASHBOARD.md","CERTIFIED_RESULTS.md"):
    path=H/f;s=path.read_text("utf8");a=s.index("<!-- c4 -->")+len("<!-- c4 -->");e=s.index("<!-- fin c4 -->")
    s=s[:a]+"\n"+msg+"\n"+s[e:]
    s=s.replace("**Mejor cota universal demostrada en esta campaña: β < 488999/20000000 = 0,02444995.**","**Primer descenso después de 489/20000: β < 488999/20000000 = 0,02444995.**")
    if f=="DASHBOARD.md":
        s=s.replace("| \\(0,024\\) | Investigación activa |","| 0,0242 y 0,0241 | Dos y siete intervalos con recuento doble |\n| 0,024 | Once intervalos y 4.510 precios con recuento doble |\n| 0,023999999 | Descuento universal certificado |")
    path.write_text(s,"utf8")
for f,line in {"RESEARCH_LOG.md":msg,"ABLATION.md":"A 0,0241 el catálogo estático cerró siete intervalos. A 3/125, el primer catálogo congelado de C4 dejó cinco intervalos abiertos; la transferencia de los cuadrados de un intervalo a los demás y el precio de los SDP locales cerraron los cinco. En total se comprobaron once intervalos a 3/125. La transferencia posterior descontó 10⁻⁹ sin otra optimización. [Partición inicial](c4_master/p240_partition.json) · [Partición final](c4_master/c5window240_partition.json) · [Certificados](ENTREGA_489/global_3d125/FREEZE.json)","NO_GO.md":"El precio condicionado de pentágonos deducido del preprint de Xu dio 0 separaciones de 508 precios distintos en tres distribuciones del SDP. Se ensayaron todas las uniones de firmas de tres raíces. La entrada externa queda fuera de las cotas anunciadas. [Contrato y normalización](c2_marked/PENTAGON_CONTRACT.md) · [Cálculo](c2_marked/pentagon_probe.py) · [Preprint de Xu](https://arxiv.org/abs/2610.40691v1)","OPEN_OBLIGATIONS.md":"El descuento de 10⁻⁹ bajo 3/125 está congelado. Se estudia un descenso a 0,02397 con un corte barato reforzado. El ensayo a 0,0239 se extiende a las colas sin presuponer el valor del corte. [Ensayo exterior](c2_marked/WORLD_CONTRACT.md)","NOVELTY_AUDIT.md":"Los once certificados de 3/125 conservan las compras y coeficientes atribuidos a Eriksson. El descuento uniforme bajo 3/125 combina la nueva rigidez de un corte con dos raíces y la estabilidad de los once funcionales. [Prueba del descuento](margin/closure489/BELOW_024.md) · [Corte barato formalizado](margin/closure489/CheapEndpoint.lean)"}.items():
    path=H/f;s=path.read_text("utf8")
    if "<!-- discount-cycle -->" not in s:
        title,body=s.split("\n",1);path.write_text(title+"\n\n<!-- discount-cycle -->\n"+line+"\n\n"+body.lstrip("\n"),"utf8")
print("23999999/1000000000")
