import Main_CenteredCensusValue
open Finset R3Spectral
namespace SparseHalfSuite.CenteredCensus
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def off (S : M I) (i j : I) := if i=j then 0 else S i j

theorem diagonal_psd (S : M I) (sy : symm S) (dd : ∀ i,(∑ j, |off S i j|)≤S i i) : PSD S := by
  intro y
  let K := off S
  let D := fun i=>S i i
  let a := fun i=>∑ j,|K i j|
  have sk (i j) : K i j=K j i := by
    by_cases h : i=j
    · subst j;rfl
    · simp [K,off,h,Ne.symm h,sy i j]
  have entry (i j) : S i j=(if j=i then D i else 0)+K i j := by
    by_cases h : i=j
    · subst j;simp [K,off,D]
    · simp [K,off,h,Ne.symm h]
  have decomp : form S y y=(∑ i,D i*(y i)^2)+∑ i,∑ j,K i j*y i*y j := by
    unfold form row
    simp_rw [entry,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    congr 1 <;> apply sum_congr rfl <;> intro i _
    · ring
    · apply sum_congr rfl;intro j _;ring
  have swap : (∑ i,∑ j,|K i j| *(y j)^2)=∑ i,a i*(y i)^2 := by
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    simp only [a,Finset.sum_mul];apply sum_congr rfl;intro j _;rw [sk]
  have pair (i j) : 0≤ |K i j| *(y i)^2+|K i j| *(y j)^2+2*(K i j*y i*y j) := by
    rcases le_total 0 (K i j) with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h (sq_nonneg (y i+y j))]
    · rw [abs_of_nonpos h]
      nlinarith only [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (y i-y j))]
  have pos:=sum_nonneg (s:=univ) (fun i _=>sum_nonneg (s:=univ) (fun j _=>pair i j))
  simp only [sum_add_distrib,←Finset.mul_sum] at pos
  have same : (∑ i,∑ j,|K i j| *(y i)^2)=∑ i,a i*(y i)^2 := by simp [a,Finset.sum_mul]
  rw [same,swap] at pos
  have slack:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_right (dd i) (sq_nonneg (y i)))
  change (∑ i,a i*(y i)^2)≤∑ i,D i*(y i)^2 at slack
  rw [decomp];linarith

omit [DecidableEq I] in
theorem gram_psd (H : M I) : PSD (fun i j=>∑ k,H i k*H j k) := by
  intro y
  let f (i j k:I):=y i*(H i k*H j k*y j)
  have swaps (i:I) : (∑ j,∑ k,f i j k)=∑ k,∑ j,f i j k := sum_comm
  have eq : form (fun i j=>∑ k,H i k*H j k) y y=∑ k,(∑ i,y i*H i k)^2 := by
    unfold form row
    simp only [Finset.sum_mul,Finset.mul_sum]
    change (∑ i,∑ j,∑ k,f i j k)=_
    simp_rw [swaps];rw [Finset.sum_comm];apply sum_congr rfl;intro k _
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;dsimp [f];ring
  rw [eq];exact sum_nonneg (fun _ _=>sq_nonneg _)

theorem restore_pivot (X : M I) (u : V I) (p : I) (up : u p≠0) (sy : symm X)
    (center : ∀ i,row X u i=0) (reduced : ∀ y : V I,y p=0→0≤form X y y) : PSD X := by
  intro x
  let k := -(x p/u p)
  let y := fun i=>1*x i+k*u i
  have zero : ∀ z,form X z u=0 := by intro z;simp [form,center]
  have straight : form X y y=form X x x := by
    change form X (fun i=>1*x i+k*u i) y=_
    rw [form_add_left,form_symm sy u y,zero,mul_zero,add_zero,one_mul]
    dsimp only [y];rw [form_add_right,zero,mul_zero,add_zero,one_mul]
  have yp : y p=0 := by dsimp [y,k];field_simp
  rw [←straight];exact reduced y yp
end
end SparseHalfSuite.CenteredCensus
#print axioms SparseHalfSuite.CenteredCensus.diagonal_psd
#print axioms SparseHalfSuite.CenteredCensus.gram_psd
#print axioms SparseHalfSuite.CenteredCensus.restore_pivot
