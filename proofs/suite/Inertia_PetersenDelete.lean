import Inertia_PetersenColourHalf
import Inertia_PetersenRemovalHalf
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open TraceCut Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

def splitOff (r : I) : (Unit⊕{j : I // j≠r})≃I where
  toFun := Sum.elim (fun _=>r) Subtype.val
  invFun x := if h : x=r then .inl () else .inr ⟨x,h⟩
  left_inv := by
    rintro (u|v)
    · cases u;simp
    · simp [v.property]
  right_inv x := by by_cases h : x=r <;> simp [h]

theorem delete_half (r : I) (ir : Irreflexive E) {A : M (I×Fin 10)} (model : Completed A E)
    {p : V I} (hp : capacities p) (light : value p (traceRow E univ r)≤(8/15)*(1-p r))
    (rest : ∀ q : V {j : I // j≠r},capacities q →goodHands (pullPanels Subtype.val A) q) :
    goodHands A p := by
  classical
  let J := {j : I // j≠r}
  let e : (Unit⊕J)≃I := splitOff r
  let d := ∑ j : J,p j.val
  have total : p r+d=1 := by
    have eq := (pull_capacities e hp).2
    simpa only [Fintype.sum_sum_type,Fintype.sum_unique] using eq
  have rebill : (∑ j : J,if E r j.val then p j.val else 0)≤(8/15)*d := by
    rw [total_row e,Fintype.sum_sum_type,Fintype.sum_unique] at light
    change (if E r r then p r else 0)+(∑ j : J,if E r j.val then p j.val else 0)≤_ at light
    rw [if_neg (ir r),zero_add] at light;linarith only [total,light]
  have dp : 0≤d := sum_nonneg (fun j _=>hp.1 _)
  let q (j : J) := p j.val/d
  have ren j : d*q j=p j.val := by
    by_cases zero : d=0
    · have h := single_le_sum (f:=fun i : J=>p i.val) (fun k _=>hp.1 _) (mem_univ j)
      change p j.val≤d at h;rw [zero,zero_mul];linarith only [h,zero,hp.1 j.val]
    · dsimp [q];field_simp
  have witness : goodHands (pullPanels Subtype.val A) q := by
    by_cases zero : d=0
    · refine ⟨fun _=>hand 0,fun _=>hand_five 0,?_⟩
      simp [pieceDraw,q,zero,energy,R4Rounding.cost,form,row]
    · apply rest q
      refine ⟨fun j=>div_nonneg (hp.1 _) dp,?_⟩
      change (∑ j : J,p j.val/d)=1;simp only [div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ zero
  apply goodHands_reindex e
  exact removal_half (E:=fun i j=>E (e i) (e j)) (model.pull e e.injective) (pull_capacities e hp)
    (p r) rfl d total q ren rebill witness
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.delete_half
