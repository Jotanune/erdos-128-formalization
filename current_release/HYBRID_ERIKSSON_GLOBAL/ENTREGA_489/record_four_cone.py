"""Preserve the exact cone ablation and the scope of the physical four-type branch."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from record_world import H,D,replace,read
from fractions import Fraction as F
def main():
    fn="ablate_anchor_c8warm239last_47597d160000_3d10.json";z=read(D/fn)
    assert z["without_lift"]==409 and z["nonnegative_fixed_hosts"]==237 and F(z["minimum_remaining"])>0
    assert min(map(F,z["lift_prices"]))<0
    mem="En [47597/160000,3/10], el dual de 239/10000 usa 410 filas. Al borrar la única fila del producto de cuatro vértices, 237 precios pierden el signo negativo a multiplicadores fijos. Una distribución racional sobre los 410 tipos tiene esperanza estrictamente positiva para cada una de las otras 409 filas. Por dualidad elemental, incluso reoptimizando sus pesos no negativos, esas 409 filas por sí solas no pueden dar un precio estrictamente negativo en los 410 tipos. El enunciado se refiere a ese conjunto finito de filas activas. [Distribución y mínimo exactos](ENTREGA_489/"+fn+")"
    replace("ABLATION.md","four_cone",mem);replace("NO_GO.md","four_cone",mem)
    replace("RESEARCH_LOG.md","select_four","Dos marginales de 477/20000, una occidental y otra oriental, seleccionaron el mismo evento de cuatro vértices al buscar el mayor defecto de independencia después de una bifurcación. El evento reúne los tipos 2K₂, K₂ con dos sitios aislados y P₄. En ambos casos las dos ramas excluyen la marginal individual y pasan 5.740 comparaciones de precios y controles con pesos uniformes y desiguales sobre seis grafos. La cobertura de una banda requiere excluir todas sus distribuciones en ambas ramas. [Contrato y prueba](c2_marked/SCALAR_BRANCH.md) · [Oeste](c4_master/branch4/p9west2385_5683d20000_1847d6400_gate.json) · [Este](c4_master/branch4/p9east2385_151d500_761d2500_gate.json)")
    replace("NEXT.md","four_split","El ensayo de dos bifurcaciones por un evento de cuatro posiciones se desarrolla sobre los priors occidental y oriental de 477/20000. Primero se verifican ambas ramas en una banda occidental completa. [Presupuesto y criterio de abandono](c2_marked/SCALAR_BRANCH.md)")
if __name__=="__main__":main()
