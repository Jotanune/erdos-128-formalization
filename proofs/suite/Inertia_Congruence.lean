import Inertia_Schur
open Finset R3Spectral
namespace SparseHalfSuite.Schur
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def image (R : I→J→ℝ) (y : V J) : V I := fun i=>∑ j,R i j*y j
def mixed (R : I→J→ℝ) (x : V I) (y : V J) := ∑ i,x i*image R y i
def correction (R Q : I→J→ℝ) : M J := fun i j=>∑ b,R b i*Q b j
def blockValue (B : M I) (R : I→J→ℝ) (D : M J) (z : V I × V J) :=
  form B z.1 z.1+2*mixed R z.1 z.2+form D z.2 z.2

theorem solved {B : M I} {R Q : I→J→ℝ} (eq : ∀ i j,(∑ b,B i b*Q b j)=R i j)
    (x : V I) (y : V J) : form B x (image Q y)=mixed R x y := by
  apply sum_congr rfl;intro i _
  congr 1
  unfold row image
  simp only [←eq,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro b _;ring

theorem correction_form (R Q : I→J→ℝ) (y : V J) :
    form (correction R Q) y y=mixed R (image Q y) y := by
  unfold form row correction mixed image
  simp only [sum_mul,mul_sum]
  conv_lhs => arg 2;intro i;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _;ring

theorem completed_square (B : M I) (sy : symm B) (D : M J) (R Q : I→J→ℝ)
    (eq : ∀ i j,(∑ b,B i b*Q b j)=R i j) (x : V I) (y : V J) (t : ℝ) :
    blockValue B R D (fun i=>1*x i+(-t)*image Q y i,fun j=>t*y j)=
    form B x x+t^2*form (fun i j=>D i j-correction R Q i j) y y := by
  classical
  let v := image Q y
  have bil : mixed R (fun i=>1*x i+(-t)*v i) (fun j=>t*y j)=
      t*mixed R x y-t^2*mixed R v y := by
    have line i : image R (fun j=>t*y j) i=t*image R y i := by
      unfold image;rw [mul_sum];apply sum_congr rfl;intro j _;ring
    unfold mixed
    simp only [line,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  have scalar : form D (fun j=>t*y j) (fun j=>t*y j)=t^2*form D y y := by
    simp only [form,row,mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  have sub : form (fun i j=>D i j-correction R Q i j) y y=form D y y-form (correction R Q) y y := by
    simp only [form,row,sub_mul,sum_sub_distrib,mul_sub]
  unfold blockValue
  change form B (fun i=>1*x i+(-t)*v i) (fun i=>1*x i+(-t)*v i)+2*_+_=_
  rw [bil,scalar,form_add_left,form_add_right,form_add_right,form_symm sy v x,solved eq x y,
    solved eq v y,sub,correction_form]
  ring

/-- Excludes a negative definite linear family of dimension d+1. A strictly
negative pullback is automatically injective. -/
def IndexAtMost (d : ℕ) {W : Type} [AddCommGroup W] [Module ℝ W] (q : W→ℝ) : Prop :=
  ¬∃ L : ((Fin d→ℝ)×ℝ)→ₗ[ℝ]W,∀ z,z≠0 → q (L z)<0

theorem schur_positive (d : ℕ) (B : M I) (sy : symm B) (R Q : I→J→ℝ) (D : M J)
    (solve : ∀ i j,(∑ b,B i b*Q b j)=R i j)
    (restriction : (Fin d→ℝ)→ₗ[ℝ]V I) (neg : ∀ u,u≠0 → form B (restriction u) (restriction u)<0)
    (index : IndexAtMost d (blockValue B R D)) :
    PSD (fun i j=>D i j-correction R Q i j) := by
  intro y
  by_contra! h
  let L : ((Fin d→ℝ)×ℝ)→ₗ[ℝ](V I × V J) :=
    { toFun := fun z=>(restriction z.1-z.2 • image Q y,z.2 • y)
      map_add' := by intro a b;ext i <;> simp [add_smul] <;> ring
      map_smul' := by intro a b;ext i <;> simp [smul_sub,smul_smul] }
  apply index
  refine ⟨L,?_⟩
  rintro ⟨u,t⟩ nz
  have calcQ : blockValue B R D (L (u,t))=
      form B (restriction u) (restriction u)+t^2*form (fun i j=>D i j-correction R Q i j) y y := by
    simpa [L,sub_eq_add_neg] using completed_square B sy D R Q solve (restriction u) y t
  rw [calcQ]
  by_cases hu : u=0
  · subst u
    have t0 : t≠0 := by intro e;apply nz;subst t;rfl
    simp only [map_zero,form,Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero t0) h
  · exact add_neg_of_neg_of_nonpos (neg _ hu) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h.le)

end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.solved
#print axioms SparseHalfSuite.Schur.correction_form
#print axioms SparseHalfSuite.Schur.completed_square
#print axioms SparseHalfSuite.Schur.schur_positive
