import Projection.Design

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


variable {n : ℕ} {b : Family}
def representative (tf : TriangleFree G) (c : Complete.{u} n b) (x : Fin n→V) : ℕ :=
  (c G tf x).choose

theorem chosen (tf : TriangleFree G) (c : Complete.{u} n b) (x : Fin n→V) :
    representative tf c x < b.size ∧
    ∃ σ : Sym n, Fits G (fun i=>x (σ i)) (graph b (representative tf c x)) :=
  (c G tf x).choose_spec

variable [Fintype V]
/-- One and the same law is used for all residuals, regardless of ties or
automorphisms in the labelled sample. -/
def expect (tf : TriangleFree G) (w : V → ℝ) (c : Complete.{u} n b) (A : ℕ → ℝ) :=
  lawMean (iid w n) (fun x => A (representative tf c x))

variable (tf : TriangleFree G) (c : Complete.{u} n b)

theorem sym_expect (w : V→ℝ) (A : ℕ→ℝ) (f : (Fin n → V)→ℝ)
    (h : ∀ i < b.size,∀ x,Fits G x (graph b i)→A i=sym f x) :
    expect tf w c A=n.factorial*lawMean (iid w n) f := by
  rw [←sym_mean]
  unfold expect
  congr 1
  funext x
  obtain ⟨hl,σ,he⟩:=chosen tf c x
  rw [h _ hl _ he,sym_permute]

theorem expect_mono (hw : Normalized w) {A B : ℕ→ℝ} (h : ∀ i < b.size,A i ≤ B i) :
    expect tf w c A ≤ expect tf w c B := by
  unfold expect lawMean
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h _ (chosen tf c x).1) ((normalized_iid hw _).1 _)

theorem expect_eq (w : V→ℝ) {A B : ℕ→ℝ} (h : ∀ i < b.size,A i = B i) :
    expect tf w c A = expect tf w c B := by
  unfold expect; congr 1
  exact funext fun x=>h _ (chosen tf c x).1

theorem expect_add (w : V→ℝ) (A B : ℕ→ℝ) :
    expect tf w c (fun i=>A i+B i)=expect tf w c A+expect tf w c B := by
  unfold expect; exact lawMean_add _ _ _

theorem expect_sub (w : V→ℝ) (A B : ℕ→ℝ) :
    expect tf w c (fun i=>A i-B i)=expect tf w c A-expect tf w c B := by
  unfold expect; exact lawMean_sub _ _ _

theorem expect_mul (w : V→ℝ) (x : ℝ) (A : ℕ→ℝ) :
    expect tf w c (fun i=>x*A i)=x*expect tf w c A := by
  unfold expect; exact lawMean_smul _ _ _

theorem expect_sum {I : Type*} [Fintype I] (w : V→ℝ) (A : I→ℕ→ℝ) :
    expect tf w c (fun i=>∑ j,A j i)=∑ j,expect tf w c (A j) := by
  unfold expect; exact avg_sum _ _ 

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.chosen
#print axioms L128.Bound23.Price.Projection.sym_expect
#print axioms L128.Bound23.Price.Projection.expect_mono
#print axioms L128.Bound23.Price.Projection.expect_eq
#print axioms L128.Bound23.Price.Projection.expect_add
#print axioms L128.Bound23.Price.Projection.expect_sub
#print axioms L128.Bound23.Price.Projection.expect_mul
#print axioms L128.Bound23.Price.Projection.expect_sum
