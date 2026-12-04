import Rigidity_RootCoordinates
open Finset
namespace SparseHalfSuite.FiveNeighbours
noncomputable section

def encode (s : Finset (Fin 5)) : Fin 16 :=
  let low := (∑ i∈s,2^i.val)%16
  ⟨(low ^^^ (if 4∈s then 15 else 0))%16, Nat.mod_lt _ (by decide)⟩

def joined (s t : Finset (Fin 5)) : Prop :=
  (s=∅ ∧ t.card=1) ∨ (t=∅ ∧ s.card=1) ∨
  (s.card=1 ∧ t.card=2 ∧ ¬Disjoint s t) ∨ (s.card=2 ∧ t.card=1 ∧ ¬Disjoint s t) ∨
  (s.card=2 ∧ t.card=2 ∧ Disjoint s t)

theorem code_injective : ∀ s t : Finset (Fin 5),s.card≤2 → t.card≤2 → encode s=encode t → s=t := by
  decide

theorem code_adjacency : ∀ s t : Finset (Fin 5),s.card≤2 → t.card≤2 →
    (joined s t ↔ FiniteCheck.Clebsch.adjacent (encode s) (encode t)=true) := by
  unfold joined
  decide

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
variable {r : I} (name : I→Fin 5) (unique : Set.InjOn name (↑(neighbors E r)))

def bits (E : I→I→Prop) [DecidableRel E] (r : I) (name : I→Fin 5) (i : I) :=
  (coords E r i).image name

include unique in
theorem bits_count (H : Strong E) (i : I) : (bits E r name i).card =
    if i=r then 0 else if E r i then 1 else 2 := by
  rw [bits,Finset.card_image_of_injOn,coords_size E H]
  exact unique.mono (coords_subset E r i)

include unique in
theorem bits_injective (H : Strong E) : Function.Injective (bits E r name) := by
  intro i j eq
  apply coords_injective E H r
  apply Finset.Subset.antisymm
  · intro a ha
    have mem : name a∈bits E r name j := eq ▸ mem_image_of_mem name ha
    obtain ⟨b,hb,ab⟩ := mem_image.mp mem
    exact (unique (coords_subset E r j hb) (coords_subset E r i ha) ab) ▸ hb
  · intro b hb
    have mem : name b∈bits E r name i := eq.symm ▸ mem_image_of_mem name hb
    obtain ⟨a,ha,ab⟩ := mem_image.mp mem
    exact (unique (coords_subset E r i ha) (coords_subset E r j hb) ab) ▸ ha

include unique in
theorem bits_adjacent (H : Strong E) {i j : I} (ij : E i j) :
    joined (bits E r name i) (bits E r name j) := by
  classical
  have diff : i≠j := fun e=>H.loop _ (e ▸ ij)
  have both {a b : I} (ra : E r a) (ab : E a b) (rb : ¬E r b) (br : b≠r) :
      ¬Disjoint (bits E r name a) (bits E r name b) := by
    have ar : a≠r := fun e=>H.loop _ (e ▸ ra)
    intro dis
    have left : name a∈bits E r name a := by simp [bits,coords,ar,ra]
    apply Finset.disjoint_left.mp dis left
    apply mem_image_of_mem
    simpa [coords,br,rb] using (mem_trace E).mpr ⟨ra,H.sym ab⟩
  have sizes := bits_count name unique H
  by_cases ir : i=r
  · subst i
    exact Or.inl ⟨by simp [bits,coords],by simp [sizes,diff.symm,ij]⟩
  by_cases jr : j=r
  · subst j
    exact Or.inr (Or.inl ⟨by simp [bits,coords],by simp [sizes,ir,H.sym ij]⟩)
  by_cases ri : E r i
  · have rj : ¬E r j := fun e=>H.triangle _ _ _ ri ij (H.sym e)
    exact Or.inr (Or.inr (Or.inl ⟨by simp [sizes,ir,ri],by simp [sizes,jr,rj],both ri ij rj jr⟩))
  by_cases rj : E r j
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [sizes,ir,ri],by simp [sizes,jr,rj],
      fun d=>both rj (H.sym ij) ri ir d.symm⟩)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [sizes,ir,ri],by simp [sizes,jr,rj],?_⟩)))
  apply Finset.disjoint_left.mpr
  intro k ik jk
  obtain ⟨a,ha,ak⟩ := mem_image.mp ik
  obtain ⟨b,hb,bk⟩ := mem_image.mp jk
  have eq := unique (coords_subset E r i ha) (coords_subset E r j hb) (ak.trans bk.symm)
  exact Finset.disjoint_left.mp (disjoint_pair_edge E H ij)
    (by simpa [coords,ir,ri] using ha) (by simpa [coords,jr,rj,←eq] using hb)

end
end SparseHalfSuite.FiveNeighbours
#print axioms SparseHalfSuite.FiveNeighbours.code_injective
#print axioms SparseHalfSuite.FiveNeighbours.code_adjacency
#print axioms SparseHalfSuite.FiveNeighbours.bits_count
#print axioms SparseHalfSuite.FiveNeighbours.bits_injective
#print axioms SparseHalfSuite.FiveNeighbours.bits_adjacent
