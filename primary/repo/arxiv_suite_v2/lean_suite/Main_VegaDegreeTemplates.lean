import Main_VegaDegreeDomainBoth
import Main_VegaDegreeDomainFull
import Main_VegaDegreeCoverWithoutY
import Main_VegaDegreeCoverWithoutCore

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts

def andrasfai (d i j : ℕ) : Bool := decide (d ≤ max i j - min i j ∧ max i j - min i j ≤ 2*d-1)

def templateOrder (d : ℕ) (mu nu : Bool) : ℕ := 3*d+7-mu.toNat-nu.toNat

/-- Labels are the inner cycle in its given order followed by a,b,c,u,v,w,x,y.
The two deletions remove inner label 2d-1 and the final outer label y.
In the variant which deletes only y, label 2d-1 comes last in its table. -/
def inherited (d : ℕ) (mu nu : Bool) (x : ℕ) : ℕ :=
  if !nu && mu && decide (x=3*d+5) then 2*d-1
  else if (mu || nu) && decide (2*d-1 ≤ x) then x+1 else x

def onOuter (p q : ℕ) : Bool :=
  [(0,4),(2,4),(2,3),(1,3),(1,5),(0,5),(6,7),(0,6),(1,6),(2,6),
    (3,7),(4,7),(5,7)].contains (min p q,max p q)

def crossOuter (d p q : ℕ) : Bool :=
  if p<d then q==0 || q==3 else if p<2*d then q==1 || q==4 else q==2 || q==5

def fullVega (d i j : ℕ) : Bool :=
  let core := 3*d-1
  if i<core then (if j<core then andrasfai d i j else crossOuter d i (j-core))
  else if j<core then crossOuter d j (i-core) else onOuter (i-core) (j-core)

def vegaAdj (d : ℕ) (mu nu : Bool) (i j : Fin (templateOrder d mu nu)) : ℕ :=
  (fullVega d (inherited d mu nu i) (inherited d mu nu j)).toNat

theorem template_symmetric (d : ℕ) (mu nu : Bool) :
    symm (fun i j => (vegaAdj d mu nu i j:ℝ)) := by
  intro i j
  simp only [vegaAdj,fullVega]
  split <;> split <;> simp_all [andrasfai,onOuter,min_comm,max_comm]

set_option maxHeartbeats 0 in
private theorem labelled :
    (∀ i j, vegaAdj 2 true true i j = Both.adj i j) ∧
    (∀ i j, vegaAdj 2 false false i j = Full.adj i j) ∧
    (∀ i j, vegaAdj 2 true false i j = WithoutY.adj i j) ∧
     ∀ i j, vegaAdj 2 false true i j = WithoutCore.adj i j := by decide

/-- The four attached matrices give the same operators as the four induced
subgraphs in the published definition, in the indicated label order. -/
theorem parameter_two (mu nu : Bool) (w : V (Fin (templateOrder 2 mu nu))) (prob : capacities w)
    (floor : ∀ i, (13:ℝ)/38 ≤ row (fun i j => (vegaAdj 2 mu nu i j:ℝ)) w i) :
    ∃ f ∈ halves w, energy (fun i j => (vegaAdj 2 mu nu i j:ℝ)) f ≤ (1:ℝ)/50 := by
  cases mu <;> cases nu
  · simp only [labelled.2.1] at floor ⊢
    obtain ⟨f,h,c⟩:=Full.all_degree_weights w prob floor
    exact ⟨f,h,c.trans (by norm_num)⟩
  · simp only [labelled.2.2.2] at floor ⊢
    obtain ⟨f,h,c⟩:=WithoutCore.all_degree_weights w prob floor
    exact ⟨f,h,c.trans (by norm_num)⟩
  · simp only [labelled.2.2.1] at floor ⊢
    obtain ⟨f,h,c⟩:=WithoutY.all_degree_weights w prob floor
    exact ⟨f,h,c.trans (by norm_num)⟩
  · simp only [labelled.1] at floor ⊢
    obtain ⟨f,h,c⟩:=Both.all_degree_weights w prob floor
    exact ⟨f,h,c.trans (by norm_num)⟩

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.template_symmetric
#print axioms SparseHalfSuite.VegaDegree.parameter_two
#print axioms SparseHalfSuite.VegaDegree.labelled
