"""Report exact two-case progress separately from the world bound."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from record_world import H,D,replace,read
from fractions import Fraction as F
def main():
    key="p9west2385_5683d20000_1847d6400";rel="c4_master/branch4/"+key+"_replay.json";s=read(H/rel)
    assert s["exhaustive"] and F(s["b"])==F(477,20000)
    p=H/"c2_marked/SCALAR_BRANCH.md";text=p.read_text("utf8")
    a="## Primer intervalo certificado"
    if a in text:text=text[:text.index(a)]
    text+="\n"+a+"\n\nEn la banda 5683/20000≤ρ≤1847/6400 y bajo β≥477/20000, el piso físico del coste de corte es 799/20000. El conjunto S detectado contiene 2K₂, una arista con dos posiciones aisladas y P₄. El pivote es t=2048/4823. En la rama z≥t basta marcar un C₄ en el segundo grupo. En la rama z≤t se marca una única arista con dos posiciones aisladas. Son los únicos términos de bifurcación en sus respectivas carteras. Los 410 precios en cada caso son estrictamente negativos. La igualdad z=t queda cubierta en ambos. [Recibo y dos carteras](../"+rel+")\n"
    p.write_text(text,"utf8")
    msg="A 477/20000 quedó excluido todo el intervalo [5683/20000,1847/6400]. La probabilidad z de observar 2K₂, una arista con dos posiciones aisladas o P₄ se compara con 2048/4823. En cada rama, cuatro muestras nuevas producen una desigualdad física distinta. El recuento independiente confirmó 820 precios negativos. [Argumento y dominio](c2_marked/SCALAR_BRANCH.md) · [Duales](%s)"%rel
    replace("CERTIFIED_RESULTS.md","two_case",msg);replace("RESEARCH_LOG.md","two_case",msg)
    r="c4_master/anchors/65d88a8f3f5bedce80f92d56555c6d015fb7d3238ece7ec30c88c9676417f16d.json";ac=read(H/r)
    assert ac["bounds"]==["119341/10000","125517/10000"]
    replace("NOVELTY_AUDIT.md","second_scalar","La búsqueda en 16 direcciones produjo otro intervalo certificado para un estadístico de cuatro vértices. Para el contraste (0,9,2,34,21,4,0) la media está entre 119341/10000 y 125517/10000 si β≥19/800, ρ∈[151/500,49019/160000] y todos los cortes cuestan al menos 3947/100000. La desigualdad de ocho muestras excluye la marginal oriental archivada. Los catorce productos de un solo extremo con una probabilidad de tipo resultaron positivos. [Dos certificados auxiliares]("+r+") · [Precios por tipo](c4_master/p9compact23875e_151d500_49019d160000_crossgate_19d800.json)")
if __name__=="__main__":main()
