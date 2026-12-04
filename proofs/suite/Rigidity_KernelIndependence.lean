import Rigidity_KernelSupport

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

theorem mass_partition (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) {S : Set X} (hs : MeasurableSet S) :
    μ.real S = ∑ i, μ.real (block c i ∩ S) := by
  have eq := occupation_total μ c hc ((integrable_const (1:ℝ)).indicator hs)
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_one] at eq
  rw [← eq]
  apply sum_congr rfl
  intro i _
  simp [occupation,setIntegral_indicator hs,setIntegral_const]

omit [Fintype I] in theorem independent_active (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    {A : M I} {W : X × X → ℝ} (eq : W =ᵐ[μ.prod μ] fun p => A (c p.1) (c p.2))
    {S : Set X} (hs : stableSet μ W S) {i j : I} (hi : μ (block c i ∩ S) ≠ 0)
    (hj : μ (block c j ∩ S) ≠ 0) : A i j = 0 := by
  by_contra edge
  have off : ∀ᵐ p ∂(μ.prod μ), p ∉ (block c i ∩ S) ×ˢ (block c j ∩ S) := by
    filter_upwards [eq,hs.2] with p row ind
    intro h
    obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := h
    apply edge
    change c p.1=i at a
    change c p.2=j at d
    exact (a ▸ d ▸ (row.symm.trans (ind b e)) : A i j = 0)
  have zero : (μ.prod μ) ((block c i ∩ S) ×ˢ (block c j ∩ S)) = 0 := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using off
  rw [Measure.prod_prod,mul_eq_zero] at zero
  exact zero.elim hi hj

theorem independent_size (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) {A : M I} {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => A (c p.1) (c p.2))
    {q : ℝ} (bound : ∀ J : Finset I, (∀ i ∈ J, ∀ j ∈ J, A i j = 0) → ∑ i ∈ J, partMass μ c i ≤ q)
    {S : Set X} (hs : stableSet μ W S) : μ.real S ≤ q := by
  classical
  let J := univ.filter (fun i => μ (block c i ∩ S) ≠ 0)
  have active {i} (h : i ∈ J) : μ (block c i ∩ S) ≠ 0 := (mem_filter.mp h).2
  calc
    _ = ∑ i, μ.real (block c i ∩ S) := mass_partition μ c hc hs.1
    _ = ∑ i ∈ J, μ.real (block c i ∩ S) := by
      apply (sum_subset (subset_univ J) ?_).symm
      intro i _ no
      have z : μ (block c i ∩ S) = 0 := by simpa [J] using no
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z
    _ ≤ ∑ i ∈ J, partMass μ c i := sum_le_sum fun _ _ => measureReal_mono inter_subset_left
    _ ≤ _ := bound J fun _ a _ b => independent_active μ c eq hs (active a) (active b)

theorem lift_independent (μ : Measure X) [IsFiniteMeasure μ] (c : X → I)
    (hc : ∀ i, MeasurableSet (block c i)) {A : M I} {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => A (c p.1) (c p.2)) (J : Finset I)
    (stable : ∀ i ∈ J, ∀ j ∈ J, A i j = 0) :
    ∃ S, stableSet μ W S ∧ μ.real S = ∑ i ∈ J, partMass μ c i := by
  let S := c ⁻¹' (J : Set I)
  have hs : MeasurableSet S := by
    have e : S = ⋃ i ∈ J, block c i := by ext x; simp [S,block]
    rw [e]; exact MeasurableSet.biUnion J.countable_toSet fun i _ => hc i
  refine ⟨S,⟨hs,eq.mono fun p h x y => h.trans (stable _ x _ y)⟩,?_⟩
  classical
  rw [mass_partition μ c hc hs]
  have clear : (∑ i ∈ J, μ.real (block c i ∩ S)) = ∑ i, μ.real (block c i ∩ S) := by
    apply sum_subset (subset_univ J)
    intro i _ no
    have dis : Disjoint (block c i) S := Set.disjoint_left.mpr fun x hx hs' =>
      no ((show c x = i from hx) ▸ (show c x ∈ J from hs'))
    simp [dis.inter_eq]
  rw [← clear]
  apply sum_congr rfl
  intro i yes
  have sub : block c i ⊆ S := by
    intro x hx
    change c x ∈ J
    rwa [show c x = i from hx]
  simp [Set.inter_eq_left.mpr sub,partMass]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.mass_partition
#print axioms SparseHalfSuite.Graphon.independent_active
#print axioms SparseHalfSuite.Graphon.independent_size
#print axioms SparseHalfSuite.Graphon.lift_independent

