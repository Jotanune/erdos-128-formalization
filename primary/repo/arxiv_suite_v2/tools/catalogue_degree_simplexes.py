"""Generate concrete signed degree-simplex certificates for the four historical graphs."""
from fractions import Fraction as Q
import json
from pathlib import Path
from census import OUT
from catalogue_degree_lean import NAMES

def source(j):
    tables=json.loads((OUT/"main_paper/en/anc/vega-degree.json").read_bytes())
    hull=json.loads((OUT/"build/catalogue-degree-hulls.json").read_bytes())["rows"][j]
    d=tables[j];name=NAMES[j];n=len(d["labels"]);inc=Q(hull["slack"])*38
    assert inc.denominator==1
    k=int(inc);scale=d["scale"]
    om=",".join(map(str,d["omega"]))
    common=f"""import Main_VegaDegreeBarycentric
import Main_VegaDegree{name}

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree.{name}
open Cuts

private def omega : Fin {n} → ℕ := fun t => (#[{om}][t.val]?).getD 0
"""
    if j<2:
        assert all(m==[i,i,"0"] for i,m in enumerate(hull["vertex_mixtures"]))
        common+=f"""private def rawAt (r i : Fin {n}) : ℤ := (capacitiesAt r i:ℤ)
"""
    else:
        entries=[[int(Q(x)*scale) for x in row] for row in hull["raw"]]
        assert all(Q(x)*scale==y for r,ys in zip(hull["raw"],entries) for x,y in zip(r,ys))
        content=",\n".join("  #["+ ",".join(map(str,r))+"]" for r in entries)
        common+=f"""private def rawRows : Array (Array Int) := #[
{content}
]
def rawAt (r i : Fin {n}) : ℤ := ((rawRows[r.val]?).getD #[])[i.val]?.getD 0
"""
    common+=f"""
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem integer_hull : SimplexTable adj omega rawAt {k} {scale} := by decide

theorem real_simplex (w : V (Fin {n})) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ θ : V (Fin {n}), capacities θ ∧ ∀ i, average θ (fun t => (rawAt t i:ℝ)/{scale}) = w i :=
  simplex_from_integers integer_hull w prob floor
"""
    if j<2:
        num,den=d["polar_bound"].split("/")
        common+=f"""
theorem all_degree_weights (w : V (Fin {n})) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (adj i j:ℝ)) w i) :
    ∃ f ∈ halves w, energy (fun i j => (adj i j:ℝ)) f ≤ ({num}:ℝ)/{den} := by
  obtain ⟨θ,law,hit⟩ := real_simplex w prob floor
  have expand : (fun i => average θ (fun t => scaled (capacitiesAt t) {scale} i))=w := by
    funext i
    simpa [scaled,rawAt] using hit i
  have sy : ∀ i j, adj i j = adj j i := by decide
  have reduced := physical_polar_mixture (fun i j => (adj i j:ℝ))
    (fun i j => by dsimp; rw [sy i j]) θ law (fun r => scaled (capacitiesAt r) {scale})
    (fun r => scaled (halfAt r) {scale}) physical_halves.2.1 physical_halves.2.2
  rwa [expand] at reduced
"""
    return common+f"""
end SparseHalfSuite.VegaDegree.{name}
#print axioms SparseHalfSuite.VegaDegree.{name}.integer_hull
#print axioms SparseHalfSuite.VegaDegree.{name}.real_simplex
"""+(f"#print axioms SparseHalfSuite.VegaDegree.{name}.all_degree_weights\n" if j<2 else "")

if __name__=="__main__":
    for j,key in enumerate(NAMES):
        (OUT/"lean_suite"/("Main_VegaDegreeDomain"+key+".lean")).write_text(source(j),"utf8",newline="\n")
