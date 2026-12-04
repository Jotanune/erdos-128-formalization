import R3_Elliptope
open Finset Filter Topology
namespace R3Spectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supporting (C X : M ι) (hX : X∈corr) (opt : IsMinOn (dotCost C) corr X) (z : V ι) :
    0≤dotCost C (slope X z 0) := by
  have q (s : ℝ) (hs : 0<s) : 0≤dotCost C (slope X z s) := by
    have le := (isMinOn_iff.mp opt) _ (twisted_corr hX z s)
    change dotCost C X ≤ dotCost C (twisted X z s) at le
    have eq : dotCost C (twisted X z s)-dotCost C X = s^2*dotCost C (slope X z s) := by
      unfold dotCost
      simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      linear_combination C i j * secant X z s i j
    have := sub_nonneg.mpr le
    rw [eq] at this
    exact nonneg_of_mul_nonneg_right this (sq_pos_of_pos hs)
  have hc : ContinuousAt (fun s => dotCost C (slope X z s)) 0 := by
    unfold dotCost slope
    fun_prop (disch := positivity)
  apply ge_of_tendsto (hc.continuousWithinAt (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with s hs using q s hs

def kernel (A : M ι) (w : V ι) : M ι := fun i j => w i*A i j*w j
noncomputable def charge (A X : M ι) (w : V ι) : V ι := fun i => -(∑ j, A i j*w j*X i j)/w i

theorem diagonal_dual (A X : M ι) (sA : symm A) (w : V ι) (positive : ∀ i, 0<w i)
    (hX : X∈corr) (opt : IsMinOn (dotCost (kernel A w)) corr X) :
    ∀ y : V ι, 0≤form A y y+∑ i,charge A X w i*(y i)^2 := by
  intro y
  let z : V ι :=fun i=>y i/w i
  have hz (i : ι) : w i*z i=y i := by dsimp [z];field_simp [ne_of_gt (positive i)]
  have swap : (∑ i,∑ j,kernel A w i j*X i j*(z j)^2) =
      ∑ i,∑ j,kernel A w i j*X i j*(z i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold kernel
    rw [sA j i,hX.1 j i]
    ring
  have sumrow : (∑ i, ∑ j,kernel A w i j*X i j*(z i)^2) =
      -(∑ i,charge A X w i*(y i)^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold charge kernel
    rw [← hz i]
    field_simp [ne_of_gt (positive i)]
    simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib]
    try apply Finset.sum_congr rfl
    try intro j _
    ring
  have mixed : (∑ i,∑ j,kernel A w i j*z i*z j)=form A y y := by
    unfold form row kernel
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [←hz i,←hz j]
    ring
  have id : dotCost (kernel A w) (slope X z 0) =
      4*(∑ i,∑ j,kernel A w i j*z i*z j) -
      2*((∑ i,∑ j,kernel A w i j*X i j*(z i)^2)+(∑ i,∑ j,kernel A w i j*X i j*(z j)^2)) := by
    unfold dotCost slope
    simp only [zero_pow (by decide : 2≠0),zero_mul,add_zero,one_mul,div_one]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,mul_add]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := supporting (kernel A w) X hX opt z
  rw [id,swap,sumrow,mixed] at h
  linarith

theorem sharpSphere (A : M ι) (sym : symm A) (c : ℝ)
    (ray : ∀ v ∈ stdSimplex ℝ ι, ∃ z : V ι, (∑ i, v i*(z i)^2)=1 ∧
       form A (fun i => v i*z i) (fun i => v i*z i)+(∑ i, v i*row A v i*(z i)^2)≤c)
    (w : V ι) (hw : w∈stdSimplex ℝ ι) (positive : ∀ i, 0<w i) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X ∧ gramCost A w X≤c/2 := by
  obtain ⟨X,hX,opt⟩:=minimum_exists A w
  have localOpt : IsMinOn (dotCost (kernel A w)) corr X := by
    intro B hB
    have h := (isMinOn_iff.mp opt) _ hB
    change (form A w w+dotCost (kernel A w) X)/2≤(form A w w+dotCost (kernel A w) B)/2 at h
    change dotCost (kernel A w) X ≤ dotCost (kernel A w) B
    linarith only [h]
  have d := diagonal_dual A X sym w positive hX localOpt
  have upper := transfer A sym c ray w hw _ d
  have price : form (diagShift A (charge A X w)) w w =
      form A w w+dotCost (kernel A w) X := by
    unfold form dotCost
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [row_shift]
    unfold charge kernel
    field_simp [ne_of_gt (positive i)]
    ring_nf
    simp only [Finset.mul_sum,Finset.sum_mul]
    try ring_nf
    try congr 1
    try apply Finset.sum_congr rfl
    try intro j _
    all_goals ring
  rw [price] at upper
  exact ⟨X,hX,opt,by change (form A w w+dotCost (kernel A w) X)/2≤c/2;linarith⟩
#print axioms sharpSphere
end R3Spectral
