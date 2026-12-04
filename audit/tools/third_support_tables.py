"""Encode the ordered support masks and rational witnesses as Lean natural numbers."""
from fractions import Fraction
from math import lcm
import json
from third_catalogue import SUITE, member
from third_colour_tables import fs

def support(mask, canonical, extras):
    return sorted(canonical + [v for k,v in enumerate(extras) if mask & (1<<k)])

def render():
    data=json.loads(member("counterexample-r13-h11-support-certificates.json"))
    pats=data["patterns"]
    canonical,extras=data["canonical"],data["extras_bit_order"]
    def vector(v): return "!["+ ",".join(map(str,v))+"]"
    base=f"""import Rigidity_SupportAlternative
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports

def pattern : Fin 20→Finset (Fin 12) := {vector(map(fs,pats))}
def graph (i j : Fin 20) := decide (Disjoint (pattern i) (pattern j))
def canonical : Finset (Fin 20) := {fs(canonical)}
def extras : Fin 8→Fin 20 := {vector(extras)}
def active (mask : ℕ) : Finset (Fin 20) :=
  canonical ∪ ((Finset.univ.filter (fun k : Fin 8=>mask.testBit k.val)).image extras)

theorem graph_symmetry : ∀ i j,graph i j=graph j i := by
  intro i j;by_cases h : Disjoint (pattern i) (pattern j)
  · simp [graph,h,h.symm]
  · have other : ¬Disjoint (pattern j) (pattern i) := fun c=>h c.symm
    simp [graph,h,other]

end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.graph_symmetry
"""
    outputs={"Rigidity_SupportFrame":base}
    for start in range(0,256,8):
        name=f"Rigidity_SupportTable{start//8:02}"
        group=f"Batch{start//8:02}"
        text=["import Rigidity_SupportFrame","open Finset",f"namespace SparseHalfSuite.ChvatalModel.Supports.{group}",""]
        for row in data["records"][start:start+8]:
            m=row["mask"]
            primal=row["kind"]=="positive_primal"
            values=list(map(Fraction,row["weights" if primal else "lambda"]))
            denom=lcm(*(x.denominator for x in values))
            nums=[0]*20
            for i,x in zip(row["support"],values):
                nums[i]=int(x*denom)
            tag="StrictFeasible" if primal else "StrictDeficit"
            text.append(f"def z{m} : Fin 20→ℕ := {vector(nums)}")
            text.append(f"theorem mask{m} : {tag} graph (active {m}) z{m} := by decide +kernel")
        text.extend(["",f"end SparseHalfSuite.ChvatalModel.Supports.{group}"])
        text.extend(f"#print axioms SparseHalfSuite.ChvatalModel.Supports.{group}.mask{m}" for m in range(start,start+8))
        outputs[name]="\n".join(text)+"\n"
    return outputs

if __name__=="__main__":
    import sys
    for name,src in render().items():
        if not sys.argv[1:] or name in sys.argv[1:]:
            path=SUITE/"lean_suite"/(name+".lean")
            path.write_text(src,encoding="utf-8",newline="\n")
            print(name)
