import ThirdDeficit

open MeasureTheory Set Filter Finset
namespace SparseHalfSuite.Graphon.Third
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J]

def trace (S : J → Set X) (x : X) : Finset J := by
  classical
  exact Finset.univ.filter fun i => x ∈ S i

omit [MeasurableSpace X] in
theorem trace_iff (S : J → Set X) (x : X) (i : J) : i ∈ trace S x ↔ x ∈ S i := by
  classical
  simp [trace]

theorem trace_fibres (S : J → Set X) (m : ∀ i, MeasurableSet (S i)) (t : Finset J) :
    MeasurableSet (block (trace S) t) := by
  classical
  have eq : block (trace S) t = ⋂ i, (if i ∈ t then S i else (S i)ᶜ) := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h i
      change trace S x = t at h
      by_cases it : i ∈ t
      · rw [if_pos it,←trace_iff,h]
        exact it
      · rw [if_neg it,Set.mem_compl_iff,←trace_iff,h]
        exact it
    · intro h
      apply Finset.ext
      intro i
      rw [trace_iff]
      by_cases it : i ∈ t
      · exact ⟨fun _ => it,fun _ => by simpa only [if_pos it] using h i⟩
      · exact ⟨fun hi => False.elim ((show x ∉ S i by
          simpa only [if_neg it,Set.mem_compl_iff] using h i) hi),fun hi => False.elim (it hi)⟩
  rw [eq]
  exact MeasurableSet.iInter fun i => by split_ifs <;> first | exact m i | exact (m i).compl

theorem trace_sum (μ : Measure X) [IsFiniteMeasure μ] (S : J → Set X)
    (m : ∀ i, MeasurableSet (S i)) :
    (∫ x, ((trace S x).card:ℝ) ∂μ) = ∑ i, μ.real (S i) ∧
    Integrable (fun x => ((trace S x).card:ℝ)) μ := by
  classical
  let f (i : J) := (S i).indicator (fun _ => (1:ℝ))
  have eq : (fun x => ((trace S x).card:ℝ)) = fun x => ∑ i, f i x := by
    funext x
    unfold trace
    rw [Finset.card_filter]
    push_cast
    rfl
  have int i : Integrable (f i) μ := (integrable_const _).indicator (m i)
  rw [eq,integral_finset_sum _ (fun i _ => int i)]
  refine ⟨Finset.sum_congr rfl ?_,integrable_finset_sum _ (fun i _ => int i)⟩
  intro i _
  simp [f,integral_indicator (m i)]

/-- A list of 3m measurable neighbourhoods, repetitions allowed.
No step representation or finite-support hypothesis is imposed. -/
theorem trace_saturation (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    (size : Fintype.card J = 3*m) (S : J → Set X) (ms : ∀ i,MeasurableSet (S i))
    (low : ∀ i, 1/3 ≤ μ.real (S i))
    (cap : ∀ᵐ x ∂μ, (trace S x).card ≤ m) :
    (∀ᵐ x ∂μ,(trace S x).card=m) ∧ ∀ i,μ.real (S i) = 1/3 := by
  have sum := trace_sum μ S ms
  have c : ∀ᵐ x ∂μ, ((trace S x).card:ℝ) ≤ m := cap.mono fun _ hx => by exact_mod_cast hx
  have left := integral_mono_ae sum.2 (integrable_const (m:ℝ)) c
  rw [sum.1] at left
  simp at left
  have total : (∑ _ : J, (1/3:ℝ)) = m := by
    simp [size]
    ring
  have eq := left.antisymm (total ▸ Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i))
  have diff : (∫ x, (m:ℝ)-(trace S x).card ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) sum.2,sum.1,eq]
    simp
  have ae := (integral_eq_zero_iff_of_nonneg_ae (c.mono fun _ h => sub_nonneg.mpr h)
    ((integrable_const (m:ℝ)).sub sum.2)).mp diff
  refine ⟨?_,?_⟩
  · filter_upwards [ae] with x hx
    exact_mod_cast (sub_eq_zero.mp (show (m:ℝ) - (trace S x).card = 0 from hx)).symm
  · intro i
    have sums : (∑ i, (μ.real (S i) - 1/3)) = 0 := by
      rw [Finset.sum_sub_distrib,total,eq,sub_self]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (low j))).mp sums i (mem_univ i))

theorem shared_trace (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (S : J → Set X) (stable : ∀ i, stableSet μ W (S i)) :
    ∀ᵐ p ∂(μ.prod μ), W p ≠ 0 → Disjoint (trace S p.1) (trace S p.2) := by
  filter_upwards [ae_all_iff.mpr (fun i => (stable i).2)] with p hp
  intro nonzero
  apply Finset.disjoint_left.mpr
  intro i h k
  exact nonzero (hp i ((trace_iff ..).mp h) ((trace_iff ..).mp k))
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.trace_iff
#print axioms SparseHalfSuite.Graphon.Third.trace_fibres
#print axioms SparseHalfSuite.Graphon.Third.trace_sum
#print axioms SparseHalfSuite.Graphon.Third.trace_saturation
#print axioms SparseHalfSuite.Graphon.Third.shared_trace
