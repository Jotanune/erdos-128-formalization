import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.HeavyCover
noncomputable section
variable {I : Type} [DecidableEq I]

def independent (E : I→I→Prop) (s : Finset I) : Prop:=∀ i∈s,∀ j∈s,¬E i j
def cover (E : I→I→Prop) (T C : Finset I) : Prop:=∀ i∈T,∀ j∈T,E i j → i∈C ∨ j∈C

/-- Heavy independent sites cost at least one unit of the light vertex
cover per site beyond the first. Isolated sites of the cover are discarded. -/
theorem heavy_independent_cover (E : I→I→Prop) (sym : Symmetric E) (w : V I) (H T : Finset I)
    (disjoint : Disjoint H T) (anti : ∀ i∈H,∀ j∈T,¬E i j) {a m c : ℝ} (pos : 0<c)
    (mass_cap : ∀ s,independent E s → (∑ i∈s,w i)<a) (heavy : ∀ i∈H,c≤w i)
    (light : ∀ i∈T,(∃ j∈T,E i j) → w i≤c) (mass : m≤∑ i∈T,w i)
    (threshold : a≤m+2*c) (J C : Finset I) (subset : J⊆H) (free : independent E J)
    (blocks : cover E T C) : J.card≤C.card+1 := by
  classical
  let K:=C.filter (fun i=>i∈T ∧ ∃ j∈T,E i j)
  have kt : K⊆T:=fun i h=>(mem_filter.mp h).2.1
  have covers : cover E T K:=by
    intro i hi j hj edge
    rcases blocks i hi j hj edge with h|h
    · exact Or.inl (mem_filter.mpr ⟨h,hi,j,hj,edge⟩)
    · exact Or.inr (mem_filter.mpr ⟨h,hj,i,hi,sym edge⟩)
  have d : Disjoint J (T \ K):=disjoint.mono subset sdiff_subset
  have ind : independent E (J∪(T \ K)):=by
    intro i hi j hj edge
    rcases mem_union.mp hi with iJ|iT <;> rcases mem_union.mp hj with jJ|jT
    · exact free i iJ j jJ edge
    · exact anti i (subset iJ) j (mem_sdiff.mp jT).1 edge
    · exact anti j (subset jJ) i (mem_sdiff.mp iT).1 (sym edge)
    · exact (covers i (mem_sdiff.mp iT).1 j (mem_sdiff.mp jT).1 edge).elim (mem_sdiff.mp iT).2 (mem_sdiff.mp jT).2
  have bound:=mass_cap _ ind
  rw [sum_union d] at bound
  have hj : ↑J.card*c≤∑ i∈J,w i:=by simpa using sum_le_sum (s:=J) (fun i mem=>heavy i (subset mem))
  have hk : (∑ i∈K,w i)≤↑K.card*c:=by
    have e (i : I) (mem : i∈K) : w i≤c:=light i (kt mem) (mem_filter.mp mem).2.2
    simpa using sum_le_sum (s:=K) e
  have split:=sum_sdiff kt (f:=w)
  by_contra! fail
  have ks : K.card≤C.card:=card_le_card (filter_subset _ _)
  have gap : (K.card:ℝ)+2≤J.card:=by exact_mod_cast (show K.card+2≤J.card by omega)
  nlinarith only [bound,hj,hk,split,mass,threshold,mul_le_mul_of_nonneg_right gap pos.le]
end
end SparseHalfSuite.HeavyCover
#print axioms SparseHalfSuite.HeavyCover.heavy_independent_cover
