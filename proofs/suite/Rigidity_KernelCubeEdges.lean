import Rigidity_KernelCubeLabels
import Rigidity_KernelRecolour

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open CubePurchase
noncomputable section
variable {X : Type} [MeasurableSpace X]

def mate : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 := Sum.elim Sum.inr Sum.inl

theorem cube_contacts : (∀ i j w v, contact (narrow w (outsideLabel i)) (narrow v (outsideLabel j)) =
    decide (j = mate i)) ∧ (∀ i w v, contact (narrow w (outsideLabel i)) (narrow v coreLabel) = bitHit v (sideNumber i)) ∧
    (∀ i w v, contact (narrow v coreLabel) (narrow w (outsideLabel i)) = bitHit v (sideNumber i)) := by decide

theorem match_needed {i j : Fin 3 ⊕ Fin 3} (h : 0 < matchingBill (outsideLabel i) (outsideLabel j)) : j = mate i := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [matchingBill,mate,outsideLabel,smallLabel,largeLabel] at * <;> split_ifs at h <;> simp_all

theorem core_or_side (t : ShoreLabel (Fin 3)) (n : t ≠ restLabel) :
    t = coreLabel ∨ ∃ i, t = outsideLabel i := by
  rcases t with (b|i)|i
  · cases b;exact Or.inl rfl;exact False.elim (n rfl)
  · exact Or.inr ⟨.inl i,rfl⟩
  · exact Or.inr ⟨.inr i,rfl⟩

theorem cube_dominance (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hw : ∀ p, W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    {A : Set X} (ind : stableSet μ W A) (K : X → ShoreLabel (Fin 3)) (core : block K coreLabel = A)
    (rest : partMass μ K restLabel=0) (w : X → Fin 8)
    (outer : W ≤ᵐ[μ.prod μ] fun p => matchingBill (K p.1) (K p.2))
    (gate : ∀ i, ∀ᵐ p ∂(μ.prod μ), K p.1=outsideLabel i → K p.2=coreLabel → 0 < W p →
      bitHit (w p.2) (sideNumber i) = true) :
    W ≤ᵐ[μ.prod μ] fun p => link (narrow (w p.1) (K p.1)) (narrow (w p.2) (K p.2)) := by
  have good : ∀ᵐ x ∂μ, K x ≠ restLabel := (positive_block_ae μ K).mono fun _ h eq => by rw [eq,rest] at h;exact (lt_irrefl _ h)
  have both := ae_all_iff.mpr gate
  have reverse := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae both
  have key (x) : K x = coreLabel ↔ x ∈ A := by rw [←core];rfl
  filter_upwards [outer,sy,ind.2,both,reverse,Measure.quasiMeasurePreserving_fst.ae good,
    Measure.quasiMeasurePreserving_snd.ae good] with p upper eq stable g r gx gy
  unfold link
  split_ifs with edge
  · exact (hw p).2
  · by_contra! pos
    apply edge
    rcases core_or_side _ gx with ax|⟨i,ax⟩ <;> rcases core_or_side _ gy with ay|⟨j,ay⟩
    · exact False.elim ((ne_of_gt pos) (stable ((key _).mp ax) ((key _).mp ay)))
    · rw [ax,ay,cube_contacts.2.2];exact r j ay ax (eq ▸ pos)
    · rw [ax,ay,cube_contacts.2.1];exact g i ax ay pos
    · rw [ax,ay] at upper
      rw [ax,ay,cube_contacts.1,decide_eq_true_eq];exact match_needed (pos.trans_le upper)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.cube_contacts
#print axioms SparseHalfSuite.Graphon.match_needed
#print axioms SparseHalfSuite.Graphon.core_or_side
#print axioms SparseHalfSuite.Graphon.cube_dominance

