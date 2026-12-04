import CheapDiscountReduction
namespace CheapDiscount
structure Iv where
  l : ℚ
  h : ℚ
  deriving Repr

namespace Iv
def has (a:Iv) (z:ℝ) : Prop := (a.l:ℝ)≤z ∧ z≤(a.h:ℝ)
def point (x:ℚ):Iv:=⟨x,x⟩
def plus (a b:Iv):Iv:=⟨a.l+b.l,a.h+b.h⟩
def sub (a b:Iv):Iv:=⟨a.l-b.h,a.h-b.l⟩
def min4 (a b c d:ℚ):ℚ:= min (min a b) (min c d)
def max4 (a b c d:ℚ):ℚ:= max (max a b) (max c d)
def times (a b:Iv):Iv:=⟨min4 (a.l*b.l) (a.l*b.h) (a.h*b.l) (a.h*b.h),
  max4 (a.l*b.l) (a.l*b.h) (a.h*b.l) (a.h*b.h)⟩
def sq (a:Iv):Iv:=⟨(max 0 (max a.l (-a.h)))^2,max (a.l^2) (a.h^2)⟩
def inv (a:Iv):Iv:=⟨1/a.h,1/a.l⟩
def divide (a b:Iv):Iv:=times a (inv b)
def clamp (a:Iv) (l h:ℚ):Iv:=⟨max a.l l,min a.h h⟩
theorem hp (x:ℚ):(point x).has x:=⟨le_rfl,le_rfl⟩
theorem hp_add (a b:Iv) {x y:ℝ} (u:a.has x) (v:b.has y) : (plus a b).has (x+y):=by
  simp only [has,plus,Rat.cast_add];exact ⟨add_le_add u.1 v.1,add_le_add u.2 v.2⟩
theorem hp_sub (a b:Iv) {x y:ℝ} (u:a.has x) (v:b.has y) : (sub a b).has (x-y):=by
  simp only [has,sub,Rat.cast_sub];exact ⟨sub_le_sub u.1 v.2,sub_le_sub u.2 v.1⟩
theorem corners {l h a b x y k:ℝ} (xl:l≤x) (xh:x≤h) (yl:a≤y) (yh:y≤b)
    (ll:l*a≤k) (lh:l*b≤k) (hl:h*a≤k) (hh:h*b≤k) : x*y≤k := by
  by_cases yp:0≤y
  · apply (mul_le_mul_of_nonneg_right xh yp).trans
    by_cases hp:0≤h
    · exact (mul_le_mul_of_nonneg_left yh hp).trans hh
    · exact (mul_le_mul_of_nonpos_left yl (le_of_not_ge hp)).trans hl
  · apply (mul_le_mul_of_nonpos_right xl (le_of_not_ge yp)).trans
    by_cases lp:0≤l
    · exact (mul_le_mul_of_nonneg_left yh lp).trans lh
    · exact (mul_le_mul_of_nonpos_left yl (le_of_not_ge lp)).trans ll

theorem hp_mul (a b:Iv) {x y:ℝ} (u:a.has x) (v:b.has y) : (times a b).has (x*y):=by
  simp only [has,times,min4,max4,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  constructor
  · apply neg_le_neg_iff.mp
    rw [←neg_mul]
    apply corners (l:=-(a.h:ℝ)) (h:=-(a.l:ℝ)) (neg_le_neg u.2) (neg_le_neg u.1) v.1 v.2
    all_goals rw [neg_mul,neg_le_neg_iff]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  · apply corners u.1 u.2 v.1 v.2
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
theorem hp_inv (a:Iv) {x:ℝ} (u:a.has x) (pos:0<a.l) : (inv a).has (1/x):=by
  have lp:0<(a.l:ℝ):=by exact_mod_cast pos
  simp only [has,inv,Rat.cast_div,Rat.cast_one]
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (lp.trans_le u.1) u.2,
    div_le_div_of_nonneg_left (by norm_num) lp u.1⟩
theorem hp_div (a b:Iv) {x y:ℝ} (u:a.has x) (v:b.has y) (pos:0<b.l) : (divide a b).has (x/y):=by
  have h:=hp_mul a (inv b) u (hp_inv b v pos)
  simpa only [one_div,←div_eq_mul_inv] using h
theorem hp_sq (a:Iv) {x:ℝ} (u:a.has x) : (sq a).has (x^2):=by
  simp only [has,sq,Rat.cast_pow,Rat.cast_max,Rat.cast_neg,Rat.cast_zero]
  have low:max 0 (max (a.l:ℝ) (-(a.h:ℝ)))≤|x|:=
    max_le (abs_nonneg _) (max_le (u.1.trans (le_abs_self _)) ((neg_le_neg u.2).trans (neg_le_abs _)))
  constructor
  · simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left 0 _) low 2
  · by_cases s:0≤x
    · exact (pow_le_pow_left₀ s u.2 2).trans (le_max_right _ _)
    · have h:=pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge s)) (neg_le_neg u.1) 2
      simpa only [neg_sq] using h.trans (le_max_left _ ((a.h:ℝ)^2))
theorem hp_clamp (a:Iv) {x:ℝ} {l h:ℚ} (u:a.has x) (v:(l:ℝ)≤x) (w:x≤(h:ℝ)) :
  (clamp a l h).has x:=by simp only [has,clamp,Rat.cast_max,Rat.cast_min];exact ⟨max_le u.1 v,le_min u.2 w⟩
end Iv
end CheapDiscount
#print axioms CheapDiscount.Iv.hp_mul
#print axioms CheapDiscount.Iv.hp_sq
