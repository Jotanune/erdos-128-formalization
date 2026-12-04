"""Identify the active physical families of a frozen world certificate from its rational multipliers."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from collections import Counter,defaultdict
from record_world import H,D,read,sha
from fractions import Fraction as F
import json
families=[
 ("Cuadrados ordinarios de banderas",("gram",),"Positividad del cuadrado de una media condicionada a las raíces. El grafo físico se muestrea con reemplazo.","c2_global/finite_lift/CATALOGUE_AND_GRAMS.md"),
 ("Compras de Eriksson sin arista, con arista y cuadráticas",("nebase","edgebase","edgesh","e2sos"),"Cada política usa sus parámetros licenciados y el techo de densidad aplicable a todo el intervalo. Las dos raíces no adyacentes pueden coincidir en el grafo físico.","audit/AUDIT.md"),
 ("Corte firmado y mitad con su complemento",("HC","mincut"),"HC usa la compra y su complemento, β≥s, densidad acotada y penalización positiva. Las filas de corte mínimo comparan un corte físico con el piso I.","c2_global/finite_lift/HC_PRICES.md"),
 ("Antivecindario común y varianza",("C060a","C060b","C086all","C086centre","cut","variance","RCOST"),"Al fijar una arista, sus vecindades son disjuntas. Se aplican las compras y las cotas de corte correspondientes al antivecindario o el presupuesto de varianza. RCOST usa las rectas válidas para el residual y el precio I del corte global.","c2_marked/RESIDUAL_LINES.md"),
 ("Cortes y cuotas con cuatro raíces",("RC4","FRC4"),"El margen de una compra o de un corte con signos por firma se multiplica por el cuadrado de otra media condicionada a las mismas cuatro raíces. Para cuotas fraccionarias se redondean los colores independientemente por vértice.","c2_marked/FRACTIONAL_ROOTED_CUTS.md"),
 ("Compras equilibradas y cúbicas",("BAL","CUB","FCUB","RATES"),"Las cuotas deben pertenecer a su dominio físico. Los mayorantes polinómicos de cada receta se comprueban en todo el intervalo de masa indicado por sus parámetros.","c2_physical/next/fractional/verified_columns.py"),
 ("Densidad y cuotas independientes",("lower","upper","LG","RHOSOS"),"Los extremos de densidad son hipótesis del mismo grafo. Con muestras disjuntas se localiza el coste de banderas o de un cuadrado. Las potencias de densidad se cuentan con aristas sobre posiciones nuevas.","c2_marked/verify_c4_slab.py"),
 ("Presupuestos de independencia",("IP4",),"Dos uniones independientes de firmas satisfacen sus cotas de masa. Se multiplican sus márgenes y un cuadrado en los sitios restantes sobre la misma realización de raíces.","c2_marked/IndependentRootProduct.lean"),
 ("Dos casos por un tipo de cuatro sitios",("B4S",),"El signo depende de la rama correspondiente de z. La unión de las dos ramas cubre todos los grafos de la banda, incluidas las masas iguales al pivote.","c2_marked/SCALAR_BRANCH.md")]
def run():
    path=D/"cases_477d20000/FREEZE.json";m=read(path);scope=defaultdict(list);counts=Counter()
    for r in m["covered"]:
        for pr in r["programs"]:
            v=read(path.parent/"snapshot"/pr["proof"])
            used=Counter(k[0].split("_")[0] for k,wt in v["active_rows"] if F(wt)>0)
            counts.update(used)
            for tag in used:scope[tag].append([r["lo"],r["hi"],pr["side"]])
    assert set(counts)=={k for title,tags,body,src in families for k in tags}
    lines=["# Dependencias matemáticas de 477/20000","","El depósito contiene las expresiones de los multiplicadores racionales y los precios de cada representante. La tabla cuenta las apariciones de filas en los 33 programas. Una misma desigualdad puede intervenir en varias bandas.","","| Familia | Filas activas | Hipótesis y construcción |","|---|---:|---|"]
    for title,tags,body,src in families:
        assert (H/src).exists();n=sum(counts[k] for k in tags);lines.append(f"| {title} | {n:,} | {body} [Fuente](../{src}) |".replace(f"{n:,}",f"{n:_}".replace("_",".")))
    lines+=["","La cadena usa siete pisos del corte. Los cambios de piso y de umbral se justifican intervalo por intervalo en el manifiesto. El lema de mezcla de densidades y la bifurcación por cuatro sitios se aplican antes del condicionamiento por el tipo de ocho posiciones. La auditoría externa al generador reconstruyó las dos carteras condicionales por un tercer conteo. [Manifiesto congelado](cases_477d20000/FREEZE.json) · [Auditoría de las ramas](../margin/closure489/S4P_AND_BRANCH477.md) · [Prueba universal](RESULTADO_MUNDIAL_477d20000.md)","","La verificación Lean de los 33 módulos de signos se complementa con las pruebas físicas de las familias y la enumeración formal del catálogo. La conexión integral en Lean del grafo a los 13.530 precios sigue abierta. [Alcance del núcleo](../c2_global/finite_lift/CATALOGUE_AND_GRAMS.md)",""]
    (D/"DEPENDENCIAS_477.md").write_text("\n".join(lines),"utf8")
    (D/"familias_477.json").write_text(json.dumps(dict(manifest=sha(path),counts=counts,programs_by_family=scope,total=sum(counts.values())),indent=2),"utf8")
    p=D/"RESULTADO_MUNDIAL_477d20000.md";s=p.read_text("utf8")
    if "DEPENDENCIAS_477.md" not in s:p.write_text(s.rstrip()+"\n\n[Familias de desigualdades activas y sus hipótesis](DEPENDENCIAS_477.md)\n","utf8")
if __name__=="__main__":run()
