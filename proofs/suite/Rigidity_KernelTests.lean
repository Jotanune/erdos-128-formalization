import Rigidity_KernelSaturation
import Finite_Half_Check

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] {n : ℕ} [NeZero n]

theorem uniform_test (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin n) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin n)) (r : Fin n → ℕ)
    (cap : ∀ i, r i ≤ 2) (quota : ∑ i, r i = n) (adj : Fin n → Fin n → Bool) :
    let f := fun x => (r (c x) : ℝ) / 2
    f ∈ physical μ ∧ kernelEnergy μ (fun p => FiniteCheck.realMatrix adj (c p.1) (c p.2)) f =
      (FiniteCheck.bill adj r : ℝ) / (8*(n:ℝ)^2) := by
  let k := fun i => (r i : ℝ)/2
  have bounds i : k i ∈ Set.Icc 0 1 := by
    have h : (r i : ℝ) ≤ 2 := by exact_mod_cast cap i
    exact ⟨by dsimp [k];positivity,by dsimp [k];linarith⟩
  have int : Integrable (fun x => k (c x)) μ := (integrable_const (1 : ℝ)).mono'
    ((measurable_of_countable k).comp hc).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bounds _).1]; exact (bounds _).2)
  have hb (i : Fin n) : MeasurableSet (block c i) := hc (measurableSet_singleton i)
  have mass : occupation μ c (fun x => k (c x)) = fun i => (r i : ℝ)/(2*(n:ℝ)) := by
    ext i
    unfold occupation
    rw [setIntegral_congr_fun (hb i) (g := fun _ => k i) (fun _ hx => congrArg k hx),
        setIntegral_const, smul_eq_mul]
    change partMass μ c i * k i = _
    rw [masses]
    simp [Regular.uniform,Regular.orderR,k,div_eq_mul_inv]
    ring
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨⟨int, Eventually.of_forall (fun x => bounds (c x)), ?_⟩, ?_⟩
  · change (∫ x, k (c x) ∂μ) = _
    rw [← occupation_total μ c hb int,mass,← sum_div,← Nat.cast_sum,quota]
    field_simp
    ring
  · change kernelEnergy μ _ (fun x => k (c x)) = _
    rw [block_energy μ c hb _ int,mass,FiniteCheck.quota_cost]

theorem restore_uniform [Countable J] (μ : Measure X) [IsFiniteMeasure μ]
    (c : X → Fin n) (hc : Measurable c) (masses : partMass μ c = Regular.uniform (Fin n))
    (adj : Fin n → Fin n → Bool) (r : J → Fin n → ℕ)
    (cap : ∀ j i, r j i ≤ 2) (quota : ∀ j, ∑ i, r j i = n)
    (cover : ∀ i k, adj i k = true → ∃ j, 0 < r j i ∧ 0 < r j k)
    {W : X × X → ℝ} (mw : Measurable W) (bw : ∀ p, W p ∈ Set.Icc 0 1)
    (order : W ≤ᵐ[μ.prod μ] fun p => FiniteCheck.realMatrix adj (c p.1) (c p.2))
    (pay : ∀ j, (FiniteCheck.bill adj (r j) : ℝ)/(8*(n:ℝ)^2) ≤ kernelBeta μ W) :
    W =ᵐ[μ.prod μ] fun p => FiniteCheck.realMatrix adj (c p.1) (c p.2) := by
  let U := fun p : X × X => FiniteCheck.realMatrix adj (c p.1) (c p.2)
  have mU : Measurable U := (measurable_of_countable (fun q : Fin n × Fin n =>
    FiniteCheck.realMatrix adj q.1 q.2)).comp ((hc.comp measurable_fst).prodMk (hc.comp measurable_snd))
  have bU p : U p ∈ Set.Icc 0 1 := by dsimp [U,FiniteCheck.realMatrix]; split <;> constructor <;> norm_num
  have tests j := uniform_test μ c hc masses (r j) (cap j) (quota j) adj
  apply restore_blocks μ mU mw bU bw order (fun j x => (r j (c x):ℝ)/2)
    (fun j => (tests j).1) (fun j => (tests j).2.le.trans (pay j))
  apply Eventually.of_forall
  intro p h
  have edge : adj (c p.1) (c p.2) = true := by
    by_contra e
    simp [U,FiniteCheck.realMatrix,e] at h
  obtain ⟨j,hi,hk⟩ := cover _ _ edge
  exact ⟨j,mul_pos (div_pos (by exact_mod_cast hi) (by norm_num))
    (div_pos (by exact_mod_cast hk) (by norm_num))⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.uniform_test
#print axioms SparseHalfSuite.Graphon.restore_uniform

