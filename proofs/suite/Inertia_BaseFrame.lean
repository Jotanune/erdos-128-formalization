import Inertia_Congruence
import Inertia_Pendant
import Inertia_TwoStep
import Inertia_Missing
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def product (A : I→J→ℝ) (B : J→K→ℝ) : I→K→ℝ := fun i k=>∑ j,A i j*B j k

omit [Fintype I] in
theorem image_product (A : I→J→ℝ) (B : J→K→ℝ) (x : V K) :
    image A (image B x)=image (product A B) x := by
  funext i;unfold image product
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro j _;ring

theorem transpose_mixed (A : I→J→ℝ) (B : I→K→ℝ) (x : V K) (y : V J) :
    mixed A (image B x) y=mixed (product (fun k i=>B i k) A) x y := by
  unfold mixed image product
  simp only [sum_mul,mul_sum]
  conv_lhs => arg 2;intro i;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _;ring

def frame (U : I→J→ℝ) : V J→ₗ[ℝ]V I where
  toFun := image U
  map_add' := by intro x y;funext i;simp [image,mul_add,sum_add_distrib]
  map_smul' := by intro c x;funext i;simp [image,mul_left_comm,mul_sum]

theorem pullback_form (B : M I) (U : I→J→ℝ) (x y : V J) :
    form B (frame U x) (frame U y)=form (product (fun j i=>U i j) (product B U)) x y := by
  change (∑ i,image U x i*image B (image U y) i)=_
  rw [image_product]
  exact transpose_mixed (product B U) U x y

def expected (k : ℤ) (i j : Fin 3) : ℤ :=
  if i=j then (if i=2 then -k else -2) else if i≠2 ∧ j≠2 then -1 else 0

def adjacencyZ (b : Block) (i j : Fin b.rows.length) : ℤ :=
  if b.rows[i.val]!.testBit j.val then 1 else 0

def basisZ (third : List ℤ) {n : ℕ} (i : Fin n) (j : Fin 3) : ℤ :=
  if j=0 then (if i.val=0 then 1 else if i.val=1 then -1 else 0)
  else if j=1 then (if i.val=2 then 1 else if i.val=3 then -1 else 0)
  else third[i.val]!

def GramTable (b : Block) (v : List ℤ) (k : ℤ) : Prop :=
  ∀ i j : Fin 3,(∑ a : Fin b.rows.length,basisZ v a i*(∑ c : Fin b.rows.length,adjacencyZ b a c*basisZ v c j))=expected k i j
instance (b : Block) (v : List ℤ) (k : ℤ) : Decidable (GramTable b v k) :=
  inferInstanceAs (Decidable (∀ _i _j : Fin 3,_))

theorem pendant_frame : GramTable Pendant.block [-1,-1,1,1,-1,2] 2 := by decide
theorem two_step_frame : GramTable TwoStep.block [-2,0,0,0,0,2,-2] 8 := by decide
theorem missing_frame : GramTable Missing.block [-2,-2,0,0,0,2,2] 8 := by decide

theorem negative_expected {k : ℤ} (kp : 0<k) (u : V (Fin 3)) (nz : u≠0) :
    form (fun i j=>(expected k i j:ℤ)) u u<0 := by
  have asSum (f : Fin 3→ℝ) : (∑ i,f i)=f 0+(f 1+f 2) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  have id : form (fun i j=>(expected k i j:ℤ)) u u=
      -(u 0+u 1)^2-(u 0)^2-(u 1)^2-k*(u 2)^2 := by
    have a : (0:Fin 3)≠1 := by decide
    have b : (0:Fin 3)≠2 := by decide
    have c : (1:Fin 3)≠2 := by decide
    simp only [form,row,asSum];norm_num [expected,a,b,c,a.symm,b.symm,c.symm];ring
  rw [id]
  have kpos : (0:ℝ)<k := by exact_mod_cast kp
  by_contra! h
  have p := mul_nonneg kpos.le (sq_nonneg (u 2))
  have z0 : u 0=0 := by nlinarith only [h,p,sq_nonneg (u 0+u 1),sq_nonneg (u 1),sq_nonneg (u 0)]
  have z1 : u 1=0 := by nlinarith only [h,p,sq_nonneg (u 0+u 1),sq_nonneg (u 0),sq_nonneg (u 1)]
  have z2 : u 2=0 := by
    by_contra ne
    have := mul_pos kpos (sq_pos_of_ne_zero ne)
    rw [z0,z1] at h;nlinarith
  apply nz
  funext i;have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl <;> assumption

theorem base_negative (b : Block) (v : List ℤ) (k : ℤ) (kp : 0<k) (table : GramTable b v k) :
    ∃ L : V (Fin 3)→ₗ[ℝ]V (Fin b.rows.length),
      ∀ u,u≠0 → form (fun i j=>(adjacencyZ b i j:ℤ)) (L u) (L u)<0 := by
  let B (i j : Fin b.rows.length) : ℝ := adjacencyZ b i j
  let U (i : Fin b.rows.length) (j : Fin 3) : ℝ := basisZ v i j
  have entries (i j : Fin 3) : product (fun j i=>U i j) (product B U) i j=(expected k i j:ℤ) := by
    unfold product;dsimp [U,B];exact_mod_cast table i j
  refine ⟨frame U,fun u nz=>?_⟩
  change form B (frame U u) (frame U u)<0
  rw [pullback_form,show product (fun j i=>U i j) (product B U)=(fun i j=>(expected k i j:ℝ)) from
    funext (fun i=>funext (entries i))]
  exact negative_expected kp u nz
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.image_product
#print axioms SparseHalfSuite.Schur.transpose_mixed
#print axioms SparseHalfSuite.Schur.pullback_form
#print axioms SparseHalfSuite.Schur.pendant_frame
#print axioms SparseHalfSuite.Schur.two_step_frame
#print axioms SparseHalfSuite.Schur.missing_frame
#print axioms SparseHalfSuite.Schur.negative_expected
#print axioms SparseHalfSuite.Schur.base_negative
