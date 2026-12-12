import Erdos128.PhysicalDuality
import Mathlib.Data.Fintype.BigOperators

/-! Exact finite sampling over a fixed weighted object. The two extension
blocks use independent positions. Repeated vertices are allowed. -/
noncomputable section
open Erdos128
namespace L128.Flags
variable {R A B I : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype I]

def productLaw (p : A → ℝ) (q : B → ℝ) (z : A × B) := p z.1 * q z.2

theorem product_normalized {p : A → ℝ} {q : B → ℝ} (hp : Normalized p)
    (hq : Normalized q) : Normalized (productLaw p q) := by
  refine ⟨fun z => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  simp only [productLaw,Fintype.sum_prod_type, ← Finset.mul_sum,hq.2,mul_one,hp.2]

theorem fubini (p : A → ℝ) (q : B → ℝ) (F : A → B → ℝ) :
    lawMean (productLaw p q) (fun z => F z.1 z.2) =
      lawMean p (fun a => lawMean q (F a)) := by
  simp only [lawMean,productLaw,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem independent (p : A → ℝ) (q : B → ℝ) (F : A → ℝ) (G : B → ℝ) :
    lawMean (productLaw p q) (fun z => F z.1 * G z.2) = lawMean p F * lawMean q G := by
  simp only [lawMean,productLaw,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def block (p : A → ℝ) (f : R → A → ℝ) (r : R) :=
  lawMean p (f r)

def joint (w : R → ℝ) (p : A → ℝ) (f : R → I → A → ℝ) (i j : I) :=
  lawMean w fun r => lawMean (productLaw p p) fun z => f r i z.1 * f r j z.2

omit [Fintype I] in
theorem joint_gram (w : R → ℝ) (p : A → ℝ) (f : R → I → A → ℝ) (i j : I) :
    joint w p f i j = lawMean w (fun r => lawMean p (f r i) * lawMean p (f r j)) := by
  simp only [joint,independent]

theorem gram_id (w : R → ℝ) (F : R → I → ℝ) (c : I → ℝ) :
    (∑ i, ∑ j, c i * c j * lawMean w (fun r => F r i * F r j)) =
      ∑ r, w r * (∑ i, c i * F r i)^2 := by
    simp only [lawMean, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
theorem joint_psd (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (p : A → ℝ)
    (f : R → I → A → ℝ) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * joint w p f i j := by
  simp only [joint_gram]
  rw [gram_id w (fun r i => lawMean p (f r i))]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (sq_nonneg _)

end L128.Flags
