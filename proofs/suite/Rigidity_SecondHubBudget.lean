import Rigidity_SecondCentreBlock
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def unseen (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 25) (w : V I) (z : I) (s : Bool) :=
  omitted (fun i : Fibre φ (centralL s)=>w i.val) (fun i : Fibre φ (centralR s)=>w i.val)
    (seenFibre E φ z (centralL s)) (seenFibre E φ z (centralR s))

theorem unpaid (φ : I→Fin 25) (w : V I) (z : I) (s : Bool) :
    unseen E φ w z s=push φ w (centralL s)+push φ w (centralR s)
      -fibreField E φ w z (centralL s)-fibreField E φ w z (centralR s) := by
  have one (k : Fin 25) : (∑ i∈(seenFibre E φ z k)ᶜ,w i.val)=push φ w k-fibreField E φ w z k := by
    have bill:=sum_add_sum_compl (seenFibre E φ z k) (fun i=>w i.val)
    rw [fibre_total] at bill
    have paid : (∑ i∈seenFibre E φ z k,w i.val)=fibreField E φ w z k := by simp [seenFibre,fibreField,sum_filter]
    rw [paid] at bill;linarith
  unfold unseen omitted;rw [one,one];ring

theorem hub_exhaustion (sy : Symmetric E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) (z : Fibre φ 20) :
    unseen E φ w z.val false+unseen E φ w z.val true=push φ w 20 := by
  let f:=fibreField E φ w z.val
  have cut : (∑ j∈({5,6,14,15}:Finset (Fin 25)),f j)=row (matrixOf E) w z.val := by
    rw [←fibre_ledger E φ w z.val]
    apply sum_subset (subset_univ _);intro j _ off;apply fibre_miss;intro y label edge
    have dis:=m.edge _ _ edge;rw [z.property,label] at dis;exact off (hub_targets _ dis)
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at cut
  rw [reg] at cut
  obtain ⟨_,_,_,_,a,b,c,_⟩:=residual_weights sy m w law positive reg high none
  rw [unpaid,unpaid]
  change push φ w 5+push φ w 15-f 5-f 15+(push φ w 6+push φ w 14-f 6-f 14)=push φ w 20
  linarith only [cut,a,b,c]

def HasMiddleEdge (E : I→I→Prop) (φ : I→Fin 25) (s : Bool) :=
  ∃ (i : Fibre φ (centralL s)) (j : Fibre φ (centralR s)),E i.val j.val

theorem hub_half_blocks (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (law : capacities w) (positive : ∀ x,0<w x) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y)
    (both : ∀ s,HasMiddleEdge E φ s) (z : Fibre φ 20) (s : Bool) :
    unseen E φ w z.val s=(∑ h : Fibre φ 20,w h.val)/2 := by
  have bound (j : Bool) : (∑ h : Fibre φ 20,w h.val)/2≤unseen E φ w z.val j :=
    (block_price (centre_block sy tf m w law positive reg high none j) (both j) z).1
  have full:=hub_exhaustion sy m w law positive reg high none z
  rw [←fibre_total] at full
  cases s <;> linarith only [bound false,bound true,full]
end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.unpaid
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.hub_exhaustion
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.hub_half_blocks

