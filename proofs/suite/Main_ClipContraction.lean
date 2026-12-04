import Main_OddRepair
open Finset R3Spectral
namespace SparseHalfSuite.OddRepair
noncomputable section
variable {I : Type} [Fintype I]

def clip (x : ℝ) := max (-1) (min 1 x)

theorem clip_box (x : ℝ) : -1≤clip x ∧ clip x≤1 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_odd (x : ℝ) : clip (-x)= -clip x := by
  simp only [clip,max_def,min_def]
  split_ifs <;> linarith
                                                                  
theorem clip_short (a b : ℝ) : |clip a-clip b|≤|a-b| := by
  have monotone : Monotone clip := fun x y h=>max_le_max_left _ (min_le_min_left _ h)
  have excess (x y : ℝ) (xy : x≤y) : clip y-clip x≤y-x := by
    unfold clip
    rcases le_total x (-1) with xL|xU
    · have xx : max (-1:ℝ) (min 1 x)= -1 := max_eq_left ((min_le_right _ _).trans xL)
      rw [xx]
      apply sub_le_iff_le_add.mpr
      exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    · by_cases x1 : x≤1
      · rw [min_eq_right x1,max_eq_right xU]
        exact sub_le_sub_right (max_le (xU.trans xy) (min_le_right _ _)) _
      · have lo : 1≤x := le_of_not_ge x1
        rw [min_eq_left lo,min_eq_left (lo.trans xy)];linarith
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (monotone h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [excess a b h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone h)),abs_of_nonneg (sub_nonneg.mpr h)]
    apply excess _ _ h

theorem twice_en (A : M I) (sym : symm A) (w u : V I) :
    2*R4Sphere.en A w u=∑ i,∑ j,(A i j*w i*w j)*(u i+u j)^2 := by
  let V (i j : I) := (w i*u i)*(A i j*(w j*u j))
  let D (i j : I) := w i*(A i j*w j)*(u i)^2
  have eq i j : A i j*w i*w j*(u i+u j)^2=2*V i j+D i j+D j i := by
    unfold V D;rw [sym j i];ring
  have degree : (∑ i,w i*row A w i*(u i)^2)=∑ i,∑ j,D i j := by simp [row,D,mul_sum,sum_mul]
  have mixed : form A (fun i=>w i*u i) (fun i=>w i*u i)=∑ i,∑ j,V i j := by simp [V,form,row,mul_sum]
  have flip : (∑ i,∑ j,D j i)=∑ i,∑ j,D i j := sum_comm
  unfold R4Sphere.en
  simp only [eq,sum_add_distrib,←mul_sum,mixed,degree,flip];ring

theorem clip_contracts (A : M I) (sym : symm A) (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (z : V I) :
    R4Sphere.en A w (fun i=>clip (z i))≤R4Sphere.en A w z := by
  have bound (i j : I) : (clip (z i)+clip (z j))^2≤(z i+z j)^2 := by
    have short := clip_short (z i) (-z j)
    rw [clip_odd,sub_neg_eq_add,sub_neg_eq_add] at short
    nlinarith only [mul_nonneg (sub_nonneg.mpr short) (add_nonneg (abs_nonneg (z i+z j))
      (abs_nonneg (clip (z i)+clip (z j)))),sq_abs (z i+z j),sq_abs (clip (z i)+clip (z j))]
  have global := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ)
    (fun j _=>mul_le_mul_of_nonneg_left (bound i j) (mul_nonneg (mul_nonneg (nn i j) (hw.1 i)) (hw.1 j))))
  rw [←twice_en A sym w (fun i=>clip (z i)),←twice_en A sym w z] at global
  linarith

end
end SparseHalfSuite.OddRepair
#print axioms SparseHalfSuite.OddRepair.clip_box
#print axioms SparseHalfSuite.OddRepair.clip_odd
#print axioms SparseHalfSuite.OddRepair.clip_short
#print axioms SparseHalfSuite.OddRepair.twice_en
#print axioms SparseHalfSuite.OddRepair.clip_contracts
