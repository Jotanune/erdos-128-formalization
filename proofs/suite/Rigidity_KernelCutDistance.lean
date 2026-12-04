import Rigidity_KernelOccupations

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

def rectBound (μ : Measure X) (F : X × X → ℝ) (δ : ℝ) :=
  ∀ s t : Set X, MeasurableSet s → MeasurableSet t →
    |∫ p in s ×ˢ t, F p ∂(μ.prod μ)| ≤ δ

/-- Alignment with a binary partition converts the rectangle discrepancy into an integral error.
The ten Petersen classes give the factor one hundred. -/
theorem binary_alignment (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) (A : M I) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Set.Icc 0 1)
    {δ : ℝ} (cut : rectBound μ (fun p => W p - A (c p.1) (c p.2)) δ) :
    (∫ p, |W p - A (c p.1) (c p.2)| ∂(μ.prod μ)) ≤ (Fintype.card I : ℝ)^2 * δ := by
  let cp := fun p : X × X => (c p.1,c p.2)
  let F := fun p : X × X => W p - A (c p.1) (c p.2)
  have rect (i : I × I) : block cp i = block c i.1 ×ˢ block c i.2 := by
    ext p; exact Prod.mk_inj
  have blocks (i : I × I) : MeasurableSet (block cp i) := (rect i) ▸ (hc i.1).prod (hc i.2)
  have model : Measurable (fun p : X × X => A (c p.1) (c p.2)) := by
    letI : MeasurableSpace (I × I) := ⊤
    have cpM : Measurable cp := measurable_to_countable' blocks
    exact (measurable_of_countable (fun i : I × I => A i.1 i.2)).comp cpM
  have norm (p : X × X) : |F p| ≤ 1 := by
    rcases binary (c p.1) (c p.2) with e|e <;> unfold F <;> rw [e,abs_le] <;> constructor <;> linarith [(hw p).1,(hw p).2]
  have int : Integrable F (μ.prod μ) := (integrable_const (1 : ℝ)).mono'
    (hm.sub model).aestronglyMeasurable (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using norm p)
  have bound (i : I × I) : occupation (μ.prod μ) cp (fun p => |F p|) i ≤ δ := by
    have paid := cut (block c i.1) (block c i.2) (hc _) (hc _)
    change |∫ p in block c i.1 ×ˢ block c i.2, F p ∂(μ.prod μ)| ≤ δ at paid
    rw [← rect] at paid
    have here : ∀ᵐ p ∂((μ.prod μ).restrict (block cp i)), cp p = i := ae_restrict_mem (blocks i)
    rcases binary i.1 i.2 with z|o
    · have sign := here.mono fun p h => show 0 ≤ F p from by
        change 0 ≤ W p - A (cp p).1 (cp p).2
        rw [h,z,sub_zero]; exact (hw p).1
      rw [abs_of_nonneg (integral_nonneg_of_ae sign)] at paid
      exact (integral_congr_ae (sign.mono fun p h => abs_of_nonneg h)).le.trans paid
    · have sign := here.mono fun p h => show F p ≤ 0 from by
        change W p - A (cp p).1 (cp p).2 ≤ 0
        rw [h,o]; exact sub_nonpos.mpr (hw p).2
      rw [abs_of_nonpos (integral_nonpos_of_ae sign)] at paid
      unfold occupation
      rw [integral_congr_ae (sign.mono fun p h => abs_of_nonpos h),integral_neg]
      exact paid
  change (∫ p, |F p| ∂(μ.prod μ)) ≤ _
  rw [← occupation_total (μ.prod μ) cp blocks int.abs]
  calc
    _ ≤ ∑ _ : I × I, δ := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp [sq]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.binary_alignment

