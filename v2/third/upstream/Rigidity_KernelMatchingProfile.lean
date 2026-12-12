import Rigidity_KernelMatchingHalf
import Rigidity_KernelIndependence

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Countable J] [DecidableEq J]

def expensive : ShoreLabel J → Bool := Sum.elim (Sum.elim id (fun _ => false)) (fun _ => true)

theorem large_independent (μ : Measure X) [IsFiniteMeasure μ] (c : X → ShoreLabel J)
    (hc : ∀ i, MeasurableSet (block c i)) {W : X × X → ℝ} (non : ∀ p, 0 ≤ W p)
    (dom : W ≤ᵐ[μ.prod μ] fun p => matchingBill (c p.1) (c p.2)) :
    stableSet μ W {x | expensive (c x) = true} := by
  letI : MeasurableSpace (ShoreLabel J) := ⊤
  have mc : Measurable c := measurable_to_countable' hc
  have mb := (measurable_of_countable (expensive (J := J))).comp mc
  refine ⟨mb (measurableSet_singleton true), ?_⟩
  have zero {s t : ShoreLabel J} (a : expensive s = true) (b : expensive t = true) : matchingBill s t = 0 := by
    rcases s with (i|i)|i <;> rcases t with (j|j)|j
    all_goals try cases i
    all_goals try cases j
    all_goals simp_all [expensive,matchingBill]
  filter_upwards [dom] with p hp
  intro h k
  exact le_antisymm (hp.trans_eq (zero h k)) (non p)

omit [DecidableEq J] in theorem total_shores (μ : Measure X) [IsProbabilityMeasure μ] (c : X → ShoreLabel J)
    (hc : ∀ i, MeasurableSet (block c i)) {a r : ℝ} {u v : J → ℝ}
    (masses : partMass μ c = sideValues a r u v) (su : Summable u) (sv : Summable v) :
    a+r+(∑' i,u i)+(∑' i,v i)=1 := by
  have series := block_series μ c hc (integrable_const (μ := μ) (1:ℝ))
  have o : occupation μ c (fun _ => (1:ℝ)) = partMass μ c := by ext i; simp [occupation,partMass,setIntegral_const]
  rw [o,masses] at series
  simpa using (shore_sum a r su sv).unique series

omit [DecidableEq J] in theorem large_mass (μ : Measure X) [IsFiniteMeasure μ] (c : X → ShoreLabel J)
    (hc : ∀ i, MeasurableSet (block c i)) {a r : ℝ} {u v : J → ℝ}
    (masses : partMass μ c = sideValues a r u v) (sv : Summable v)
    (hS : MeasurableSet {x | expensive (c x) = true}) :
    μ.real {x | expensive (c x) = true} = r + ∑' i,v i := by
  let S := {x | expensive (c x) = true}
  let f := S.indicator (fun _ => (1:ℝ))
  have sum := block_series μ c hc ((integrable_const (μ := μ) (1:ℝ)).indicator hS)
  have o (i : ShoreLabel J) : occupation μ c f i = if expensive i then partMass μ c i else 0 := by
    unfold occupation
    rw [setIntegral_congr_fun (hc i) (g := fun _ => if expensive i then 1 else 0) (fun x hx => by
      classical
      simp only [f,S,indicator_apply,mem_setOf_eq,show c x = i from hx])]
    cases e : expensive i <;> simp [partMass,setIntegral_const]
  have target : occupation μ c f = sideValues 0 r (fun _ => 0) v := by
    ext i;rw [o,masses]
    rcases i with (b|i)|i
    · cases b <;> rfl
    · rfl
    · rfl
  change HasSum (occupation μ c f) (∫ x, f x ∂μ) at sum
  rw [target] at sum
  have e := (shore_sum 0 r (summable_zero (β := J) (α := ℝ)) sv).unique sum
  simpa [f,S,integral_indicator_const _ hS] using e.symm

theorem matching_profile (μ : Measure X) [IsProbabilityMeasure μ] (c : X → ShoreLabel J)
    (hc : ∀ i, MeasurableSet (block c i)) (r : ℝ) (u v : J → ℝ)
    (masses : partMass μ c = sideValues (2/5) r u v) (su : Summable u) (sv : Summable v)
    (positive : ∀ i, 0 < u i) (order : ∀ i, u i ≤ v i) (cap : ∀ i, v i ≤ 1/5)
    (two : ∀ i j, i ≠ j → (u i+v i)+(u j+v j) ≤ 2/5)
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (dom : W ≤ᵐ[μ.prod μ] fun p => matchingBill (c p.1) (c p.2))
    (alpha : ∀ S, stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50 ≤ kernelBeta μ W) :
    (Nonempty (J ≃ Fin 3) ∧ ∀ i, u i=1/10 ∧ v i=1/10) ∨
    (Nonempty (J ≃ Fin 1) ∧ ∀ i, u i=1/5 ∧ v i=1/5) := by
  have total := total_shores μ c hc masses su sv
  have stable := large_independent μ c hc (fun p => (hw p).1) dom
  have high := alpha _ stable
  rw [large_mass μ c hc masses sv stable.1] at high
  have rest : 0 ≤ r := by
    have h := congrFun masses (restLabel (J := J))
    exact (show 0 ≤ partMass μ c restLabel from ENNReal.toReal_nonneg).trans_eq h
  have v0 i := (positive i).le.trans (order i)
  refine Pairs.one_or_three_pairs u v su sv positive order cap (by linarith) ?_ two ?_
  · rw [su.tsum_add sv];linarith
  · intro z capz q
    have sz := Summable.of_nonneg_of_le (fun i => (capz i).1) (fun i => (capz i).2) su
    have sp : Summable (fun i => z i*v i) := Summable.of_nonneg_of_le
      (fun i => mul_nonneg (capz i).1 (v0 i)) (fun i => mul_le_mul_of_nonneg_left (cap i) (capz i).1)
      (sz.mul_right (1/5))
    obtain ⟨f,hf,paid⟩ := matching_half μ c hc (2/5) r u v z masses (by norm_num) rest capz v0 sz sv sp (by linarith)
    have cmp := energy_order μ hm (countable_model_measurable c hc matchingBill) hw
      (fun p => matching_range (c p.1) (c p.2)) dom hf
    exact (beta.trans (beta_le_test μ (fun p => (hw p).1) hf)).trans
      (cmp.trans_eq (paid.trans (tsum_congr fun _ => mul_comm ..)))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.large_independent
#print axioms SparseHalfSuite.Graphon.total_shores
#print axioms SparseHalfSuite.Graphon.large_mass
#print axioms SparseHalfSuite.Graphon.matching_profile

