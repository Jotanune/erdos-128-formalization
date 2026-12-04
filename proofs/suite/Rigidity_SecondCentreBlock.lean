import Rigidity_FibrePair
import Rigidity_SecondCentreDegree
import Rigidity_KonigTwoBlocks
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction Transport
noncomputable section

def centralL (s : Bool) : Fin 25:=if s then 6 else 5
def centralR (s : Bool) : Fin 25:=if s then 14 else 15
def indexL (s : Bool) : Fin 4:=if s then 2 else 0
def indexR (s : Bool) : Fin 4:=if s then 3 else 1
theorem indices : ∀ s,middle (indexL s)=centralL s ∧ mate (indexL s)=centralR s ∧
    middle (indexR s)=centralR s ∧ mate (indexR s)=centralL s ∧ centralL s≠centralR s := by decide +kernel
theorem central_isolation : ∀ s i j,(i=centralL s ∨ i=centralR s) → Disjoint (pattern 20) (pattern j) →
    j≠centralL s → j≠centralR s → ¬Disjoint (pattern i) (pattern j) := by decide +kernel

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
theorem centre_block (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) (s : Bool) :
    let a:=centralL s;let b:=centralR s
    CentreBlock (Fibre φ a) (Fibre φ b) (Fibre φ 20) (fun i j=>E i.val j.val)
      (fun i=>w i.val) (fun j=>w j.val) (fun z=>w z.val)
      (fun z=>seenFibre E φ z.val a) (fun z=>seenFibre E φ z.val b) := by
  intro a b
  obtain ⟨il,ml,ir,mr,diff⟩:=indices s
  change middle (indexL s)=a at il;change middle (indexR s)=b at ir
  change mate (indexL s)=b at ml;change mate (indexR s)=a at mr
  have rest (i : I) (k : Fin 25) : (∑ z : Fibre φ k with E z.val i,w z.val)=fibreField E φ w i k := by
    rw [sum_filter];apply sum_congr rfl;intro z _
    by_cases h : E i z.val
    · simp [h,sy h]
    · have off : ¬E z.val i:=fun e=>h (sy e);simp [h,off]
  refine ⟨fun i=>positive _,fun j=>positive _,?_,?_,?_,?_⟩
  · intro z i hi j hj e
    exact tf z.val i.val j.val (mem_filter.mp hi).2 e (sy (mem_filter.mp hj).2)
  · intro z U V' clean
    apply slice_maximum sy tf φ w z.val (reg _) high diff _ _ U V' clean
    · intro i j same e
      have dis:=m.edge i j e
      rcases same with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] at dis <;> exact distinct_sites _ dis
    · intro i j loc hub lj rj e
      have dis:=m.edge z.val j hub;rw [z.property] at dis
      exact central_isolation s _ _ loc dis lj rj (m.edge i j e)
  · intro i
    have d:=middle_degree sy m w law positive reg high none (indexL s) i.val (i.property.trans il.symm)
    rw [ml] at d
    have centre : (∑ z : Fibre φ 20 with i∈seenFibre E φ z.val a,w z.val)=fibreField E φ w i.val 20 := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using rest i.val 20
    rw [centre,fibre_total];change (∑ j : Fibre φ b with E i.val j.val,w j.val)+_=_
    rw [sum_filter];exact d
  · intro j
    have d:=middle_degree sy m w law positive reg high none (indexR s) j.val (j.property.trans ir.symm)
    rw [mr] at d
    have centre : (∑ z : Fibre φ 20 with j∈seenFibre E φ z.val b,w z.val)=fibreField E φ w j.val 20 := by
      simpa only [seenFibre,mem_filter,mem_univ,true_and] using rest j.val 20
    change (∑ i : Fibre φ a with E i.val j.val,w i.val)+_=_
    rw [centre,rest,fibre_total];exact d
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.indices
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.central_isolation
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.centre_block

