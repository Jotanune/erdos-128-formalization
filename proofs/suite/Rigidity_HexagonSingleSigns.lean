import Rigidity_HexagonSinglePrice
import Rigidity_SecondWitnessIndex
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def endpointLabel (k : Fin 3) (e s : Bool) : Fin 9:=
  if e then (if s then core (k+2) else core (k+1)) else side k s

theorem single_signatures (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (z : ∀ k,Fibre φ (core k)) (k : Fin 3)
    (active : RealEdge E φ k) (off₁ : ¬RealEdge E φ (k+1)) (off₂ : ¬RealEdge E φ (k+2)) :
    ∃ (q : Bool→Bool→I) (h : Bool→I) (b₀ b₁ : Bool),(∀ e s,φ (q e s)=endpointLabel k e s) ∧
      (∀ e,E (q e false) (q e true)) ∧ (∀ j,φ (h j)=core k) ∧
      ∀ e s j,E (h j) (q e s) ↔ s=SecondOccurrence.phase b₀ b₁ e j := by
  classical
  have prices:=single_prices sy tf m w law pos reg high z k active off₁ off₂
  have firstBlock:=local_block sy tf m w pos reg high k
  have secondBlock:=second_block sy tf m w law pos reg high z k off₁ off₂
  obtain ⟨x,y,a⟩:=active;obtain ⟨u,v,b⟩:=core_pair_edge sy tf m w law pos reg high k (z k)
  have f:=balanced_edge firstBlock (z k) prices.1 a
  have g:=balanced_edge secondBlock (z k) prices.2 b
  let q (e side : Bool) : I:=if e then (if side then v.val else u.val) else (if side then y.val else x.val)
  let c (j : Fibre φ (core k)):=w j.val
  let sig (e : Bool) (j : Fibre φ (core k)):=decide (E j.val (q e false))
  have half (s : Bool) : (∑ j with sig s j=true,c j)=(∑ j,c j)/2 := by
    cases s
    · simpa only [sig,q,c,Bool.false_eq_true,if_false,decide_eq_true_eq,seenFibre,mem_filter,mem_univ,true_and] using f.1
    · simpa only [sig,q,c,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,seenFibre,mem_filter,mem_univ,true_and] using g.1
  have other (e : Bool) (j : Fibre φ (core k)) : E j.val (q e true) ↔ ¬E j.val (q e false) := by
    cases e
    · simpa [q,seenFibre] using f.2 j
    · simpa [q,seenFibre] using g.2 j
  obtain ⟨z',l,r⟩:=opposite_signatures c (fun j=>pos _) (sig false) (sig true) (half false) (half true) (z k)
  let h (s : Bool):Fibre φ (core k):=if s then z' else z k
  let bits (e : Bool):= !(sig e (z k))
  have changeBit (e : Bool) : sig e z'= !(sig e (z k)) := by cases e <;> assumption
  have parity (e j : Bool) : sig e (h j)= !(SecondOccurrence.phase (bits false) (bits true) e j) := by
    cases j
    · cases e <;> simp [h,SecondOccurrence.phase,bits]
    · cases e <;> simp [h,SecondOccurrence.phase,bits,changeBit]
  refine ⟨q,fun j=>(h j).val,bits false,bits true,?_,?_,fun j=>(h j).property,?_⟩
  · intro e s;cases e <;> cases s
    · exact x.property
    · exact y.property
    · exact u.property
    · exact v.property
  · intro e;cases e
    · exact a
    · exact b
  · intro e s j
    have left : E (h j).val (q e false) ↔ SecondOccurrence.phase (bits false) (bits true) e j=false := by
      calc
        _ ↔ sig e (h j)=true := by simp [sig]
        _ ↔ _ := by rw [parity];cases SecondOccurrence.phase (bits false) (bits true) e j <;> decide
    cases s
    · exact left.trans eq_comm
    · rw [other,left];cases SecondOccurrence.phase (bits false) (bits true) e j <;> decide
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.single_signatures

