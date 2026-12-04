"""Generate all integer face tests and terminal segments from the two twelve-site hulls."""
from fractions import Fraction as Q
import json
from math import lcm
from census import OUT
from catalogue_degree_lean import NAMES

def source(j):
    d=json.loads((OUT/"main_paper/en/anc/vega-degree.json").read_bytes())[j]
    hull=json.loads((OUT/"build/catalogue-degree-hulls.json").read_bytes())["rows"][j]
    name=NAMES[j]
    scale=d["scale"]
    code=f"""import Main_VegaDegreeCutsInteger
import Main_VegaDegreeDomain{name}

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.{name}
open Cuts

private def index {{m k : ℕ}} (h : 0<k) (data : Array ℕ) (j : Fin m) : Fin k :=
  ⟨((data[j.val]?).getD 0)%k, Nat.mod_lt _ h⟩
"""
    prev=scale
    prev_size=12
    prev_name="rawAt"
    def arr(seq): return "#["+ ",".join(map(str,seq))+"]"
    for level,st in enumerate(hull["stages"],1):
        m=st["output_count"];good=st["retained_indices"];bad=st["bad"]
        ns=lcm(*(Q(x).denominator for row in st["points"] for x in row))
        table=[arr(int(Q(x)*ns) for x in r) for r in st["points"]]
        hrows=",\n".join("  "+x for x in table)
        # Discarded row is replaced by a duplicate of the first retained row.
        a=[good.index(z) if z!=bad else 0 for z in range(prev_size)]
        b=[z+len(good) for z in a]
        code+=f"""
private def points{level} : Array (Array Int) := #[
{hrows}
]
private def row{level} (j : Fin {m}) (i : Fin 12) : ℤ :=
  ((points{level}[j.val]?).getD #[])[i.val]?.getD 0
private def keep{level} : Fin {prev_size} → Fin {m} := index (by decide) {arr(a)}
private def meet{level} : Fin {prev_size} → Fin {m} := index (by decide) {arr(b)}
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem face{level} : CutTable {prev_name} row{level} {prev} {ns} {st["guard"]} {bad} keep{level} meet{level} := by decide
"""
        prev=ns;prev_size=m;prev_name="row"+str(level)
    seg=hull["vertex_mixtures"];den=lcm(*(Q(x[2]).denominator for x in seg))
    code+=f"""
private def leftEnd : Fin 42 → Fin 32 := index (by decide) {arr(x[0] for x in seg)}
private def rightEnd : Fin 42 → Fin 32 := index (by decide) {arr(x[1] for x in seg)}
private def numerator (j : Fin 42) : ℕ := ({arr(int(Q(x[2])*den) for x in seg)}[j.val]?).getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem terminal : SegmentTable row2 capacitiesAt {prev} {scale} {den} leftEnd rightEnd numerator := by decide

theorem all_degree_weights (w : V (Fin 12)) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ f ∈ halves w, energy (fun i j => (adj i j:ℝ)) f ≤ (27:ℝ)/1444 := by
  have start : Represents (rationalRows rawAt {scale}) w := real_simplex w prob floor
  have first := finite_cut face1 start (prob.1 _)
  have last := finite_cut face2 first (prob.1 _)
  obtain ⟨θ,law,hit⟩ := finite_segments terminal last
  have expand : (fun i => average θ (fun t => scaled (capacitiesAt t) {scale} i))=w := by
    funext i
    exact hit i
  have sy : ∀ i j, adj i j = adj j i := by decide
  have reduced := physical_polar_mixture (fun i j => (adj i j:ℝ))
    (fun i j => by dsimp; rw [sy i j]) θ law (fun r => scaled (capacitiesAt r) {scale})
    (fun r => scaled (halfAt r) {scale}) physical_halves.2.1 physical_halves.2.2
  rwa [expand] at reduced

end SparseHalfSuite.VegaDegree.{name}
#print axioms SparseHalfSuite.VegaDegree.{name}.face1
#print axioms SparseHalfSuite.VegaDegree.{name}.face2
#print axioms SparseHalfSuite.VegaDegree.{name}.terminal
#print axioms SparseHalfSuite.VegaDegree.{name}.all_degree_weights
"""
    return code

if __name__=="__main__":
    for j in (2,3):
        (OUT/"lean_suite"/("Main_VegaDegreeCover"+NAMES[j]+".lean")).write_text(source(j),"utf8",newline="\n")
