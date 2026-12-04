import FiniteIID

namespace HybridFiniteLift
open scoped BigOperators

noncomputable def expectation (I : Type*) {V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (w : V → ℝ) (f : (I → V) → ℝ) : ℝ := ∑ x, sampleWeight w x * f x

theorem expectation_const_mul {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (w : V → ℝ) (c : ℝ) (f : (I → V) → ℝ) :
    expectation I w (fun x => c * f x) = c * expectation I w f := by
  simp only [expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weight_join {I J V : Type*} [Fintype I] [Fintype J] (w : V → ℝ)
    (x : I → V) (y : J → V) :
    sampleWeight w (Sum.elim x y) = sampleWeight w x * sampleWeight w y := by
  simpa only [sampleWeight, Sum.elim_inl, Sum.elim_inr] using
    (Fintype.prod_sum_type (fun i : I ⊕ J => w (Sum.elim x y i)))

theorem expectation_split {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype V] (w : V → ℝ) (f : (I ⊕ J → V) → ℝ) :
    expectation (I ⊕ J) w f =
      expectation I w (fun x => expectation J w (fun y => f (Sum.elim x y))) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow I J V
  change (∑ z, sampleWeight w z * f z) = _
  calc
    _ = ∑ p : (I → V) × (J → V), sampleWeight w (Sum.elim p.1 p.2) * f (Sum.elim p.1 p.2) :=
      (Equiv.sum_comp e.symm (fun z => sampleWeight w z * f z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [weight_join, expectation, Finset.mul_sum, mul_assoc]

/-- Observable on a single iid tuple: two independent flag extensions given the shared roots. -/
def rootedProduct {R U V : Type*} (price : (R → V) → ℝ) (flag : (R → V) → (U → V) → ℝ)
    (z : R ⊕ (U ⊕ U) → V) : ℝ :=
  let r := fun i => z (Sum.inl i)
  price r * flag r (fun i => z (Sum.inr (Sum.inl i))) * flag r (fun i => z (Sum.inr (Sum.inr i)))

theorem rooted_gram_identity {R U V : Type*} [Fintype R] [Fintype U]
    [DecidableEq R] [DecidableEq U] [Fintype V] (w : V → ℝ)
    (price : (R → V) → ℝ) (flag : (R → V) → (U → V) → ℝ) :
    expectation (R ⊕ (U ⊕ U)) w (rootedProduct price flag) =
      expectation R w (fun r => price r * (expectation U w (flag r))^2) := by
  rw [expectation_split]
  apply congrArg (expectation R w)
  funext r
  rw [expectation_split]
  simp only [rootedProduct, Sum.elim_inl, Sum.elim_inr, expectation_const_mul]
  unfold expectation
  simp only [Finset.mul_sum, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem rooted_gram_nonneg {R U V : Type*} [Fintype R] [Fintype U]
    [DecidableEq R] [DecidableEq U] [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (price : (R → V) → ℝ) (hp : ∀ r, 0 ≤ price r) (flag : (R → V) → (U → V) → ℝ) :
    0 ≤ expectation (R ⊕ (U ⊕ U)) w (rootedProduct price flag) := by
  rw [rooted_gram_identity]
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (sampleWeight_nonneg hw r) (mul_nonneg (hp r) (sq_nonneg _))

end HybridFiniteLift
#print axioms HybridFiniteLift.expectation_split
#print axioms HybridFiniteLift.rooted_gram_identity
#print axioms HybridFiniteLift.rooted_gram_nonneg

