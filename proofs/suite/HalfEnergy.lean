import R4_PhysicalCut

open Finset R3Spectral
namespace SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι]

abbrev energy (A : M ι) (f : V ι) := R4Rounding.cost A f
def capacities (w : V ι) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
def halves (w : V ι) : Set (V ι) :=
  {f | (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧ ∑ i, f i = 1/2}
def beta (A : M ι) (w : V ι) : ℝ := sInf (energy A '' halves w)

theorem half_compact (w : V ι) : IsCompact (halves w) := by
  have eq : halves w = Set.Icc (0 : V ι) w ∩ {f : V ι | ∑ i, f i = 1/2} := by
    ext f
    simp only [halves, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h => ⟨⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩, h.2⟩,
      fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)

theorem half_nonempty {w : V ι} (hw : capacities w) : (halves w).Nonempty := by
  refine ⟨fun i => (1/2 : ℝ)*w i,fun i => ⟨by linarith [hw.1 i],by linarith [hw.1 i]⟩,?_⟩
  rw [← Finset.mul_sum, hw.2, mul_one]

theorem energy_cont (A : M ι) : Continuous (energy A) := by
  unfold energy R4Rounding.cost form row
  fun_prop

theorem optimum {w : V ι} (A : M ι) (hw : capacities w) :
    ∃ f ∈ halves w, energy A f = beta A w ∧ ∀ g ∈ halves w, energy A f ≤ energy A g := by
  obtain ⟨f,hf,hm⟩ := (half_compact w).exists_isMinOn (half_nonempty hw) (energy_cont A).continuousOn
  have lb : ∀ b ∈ energy A '' halves w, energy A f ≤ b := by
    rintro _ ⟨g,hg,rfl⟩
    exact hm hg
  refine ⟨f,hf, le_antisymm (le_csInf ((half_nonempty hw).image _) lb) ?_, fun _ hg => hm hg⟩
  exact csInf_le ⟨_,lb⟩ ⟨f,hf,rfl⟩

theorem beta_le {A : M ι} {w f : V ι} (hw : capacities w) (hf : f ∈ halves w) :
    beta A w ≤ energy A f := by
  obtain ⟨g,_,hg,hm⟩ := optimum A hw
  exact hg ▸ hm f hf

theorem row_upper {A : M ι} (hA : ∀ i j, A i j ≤ 1) {f : V ι}
    (hf : ∀ j, 0 ≤ f j) (i : ι) : row A f i ≤ ∑ j, f j := by
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (hf j) (hA i j)

theorem row_mono {A : M ι} (hA : ∀ i j, 0 ≤ A i j) {f g : V ι}
    (h : ∀ j, f j ≤ g j) (i : ι) : row A f i ≤ row A g i := by
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j)

theorem energy_mono {A : M ι} (hA : ∀ i j, 0 ≤ A i j) {f g : V ι}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : energy A f ≤ energy A g := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  exact mul_le_mul (h i) (row_mono hA h i)
    (sum_nonneg fun j _ => mul_nonneg (hA i j) (hf j)) ((hf i).trans (h i))

end
end SparseHalfSuite

#print axioms SparseHalfSuite.half_compact
#print axioms SparseHalfSuite.half_nonempty
#print axioms SparseHalfSuite.energy_cont
#print axioms SparseHalfSuite.optimum
#print axioms SparseHalfSuite.beta_le
#print axioms SparseHalfSuite.row_upper
#print axioms SparseHalfSuite.row_mono
#print axioms SparseHalfSuite.energy_mono
