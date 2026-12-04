import Inertia_PieceCover
import R3_Extremum
namespace SparseHalfSuite.PieceCover
noncomputable section
abbrev S : ℝ := (scale:ℤ)
def F (t : ℝ) := if 2*t≤S then t*S else t^2+(S-t)^2
def price (a u v : ℝ) := 20*(a^2*F u+(S-a)^2*F v)+a*(S-a)*(75*S-33*max u v)*S
def Contains (b : Box) (a u v : ℝ) : Prop :=
  b.al≤a ∧ a≤b.au ∧ b.ul≤u ∧ u≤b.uu ∧ b.vl≤v ∧ v≤b.vu
def Feasible (a u v : ℝ) : Prop := 8*a*u≤7*(S-a)*S ∧ 8*(S-a)*v≤7*a*S

theorem scale_pos : 0<S := by norm_num [S,scale]

theorem F_cast (n : ℤ) : F n=(moment n:ℤ) := by
  unfold moment F
  by_cases h : 2*n≤scale
  · rw [if_pos h,if_pos (show 2*(n:ℝ)≤S by exact_mod_cast h)];push_cast;rfl
  · rw [if_neg h,if_neg (show ¬2*(n:ℝ)≤S by exact_mod_cast h)];push_cast;rfl

theorem F_mono {x y : ℝ} (h : x≤y) : F x≤F y := by
  have pos := scale_pos
  unfold F
  split_ifs with hx hy hy
  · exact mul_le_mul_of_nonneg_right h pos.le
  · nlinarith only [mul_nonneg (show 0≤S/2-x by linarith) pos.le,sq_nonneg (y-S/2)]
  · exfalso;linarith
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+x-S by linarith)]

theorem F_nonneg {x : ℝ} (h : 0≤x) : 0≤F x := by
  unfold F;split
  · exact mul_nonneg h scale_pos.le
  · positivity

theorem exclude {b : Box} (ok : legal b) {a u v : ℝ} (h : Contains b a u v)
    (constraints : Feasible a u v) : ¬outside b := by
  rcases h with ⟨al,au,ul,uu,vl,vu⟩
  rcases ok with ⟨al0,_,au1,ul0,_,vl0,_⟩
  have la : 0≤(b.al:ℝ) := by exact_mod_cast al0
  have ua : (b.au:ℝ)≤S := by exact_mod_cast au1
  have lu : 0≤(b.ul:ℝ) := by exact_mod_cast ul0
  have lv : 0≤(b.vl:ℝ) := by exact_mod_cast vl0
  have h1 := mul_le_mul al ul lu (la.trans al)
  have h2 := mul_le_mul (sub_le_sub_left au S) vl lv (sub_nonneg.mpr (au.trans ua))
  have top := mul_le_mul_of_nonneg_right (sub_le_sub_left al S) scale_pos.le
  have bot := mul_le_mul_of_nonneg_right au scale_pos.le
  rintro (l|r)
  · have x : 7*(S-b.al)*S<8*(b.al:ℝ)*b.ul := by exact_mod_cast l
    linarith only [constraints.1,h1,top,x]
  · have x : 7*(b.au:ℝ)*S<8*(S-b.au)*b.vl := by exact_mod_cast r
    linarith only [constraints.2,h2,bot,x]

theorem enclosure {b : Box} (ok : legal b) {a u v : ℝ} (h : Contains b a u v) :
    price a u v≤(invoice b:ℤ) := by
  rcases h with ⟨al,au,ul,uu,vl,vu⟩
  rcases ok with ⟨al0,alH,au1,ul0,uu1,vl0,vu1⟩
  have la : 0≤(b.al:ℝ) := by exact_mod_cast al0
  have ha : S≤2*(b.al:ℝ) := by exact_mod_cast alH
  have ua : (b.au:ℝ)≤S := by exact_mod_cast au1
  have lu : 0≤(b.ul:ℝ) := by exact_mod_cast ul0
  have lv : 0≤(b.vl:ℝ) := by exact_mod_cast vl0
  have cu : (b.uu:ℝ)≤S := by exact_mod_cast uu1
  have cv : (b.vu:ℝ)≤S := by exact_mod_cast vu1
  have t1 := mul_le_mul (pow_le_pow_left₀ (la.trans al) au 2) (F_mono uu) (F_nonneg (lu.trans ul)) (sq_nonneg _)
  have t2 := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr (au.trans ua)) (sub_le_sub_left al S) 2)
    (F_mono vu) (F_nonneg (lv.trans vl)) (sq_nonneg _)
  have ab : a*(S-a)≤(b.al:ℝ)*(S-b.al) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr al) (show 0≤a+b.al-S by linarith)]
  have lmax := max_le_max ul vl
  have m1 := max_le (uu.trans cu) (vu.trans cv)
  have sp := scale_pos
  have t3 := mul_le_mul ab (show 75*S-33*max u v≤75*S-33*max (b.ul:ℝ) b.vl by linarith)
    (by linarith : 0≤75*S-33*max u v) (mul_nonneg la (sub_nonneg.mpr ((al.trans au).trans ua)))
  have t4 := mul_le_mul_of_nonneg_right t3 sp.le
  unfold price invoice
  push_cast
  rw [←F_cast,←F_cast]
  linarith only [t1,t2,t4]
end
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.scale_pos
#print axioms SparseHalfSuite.PieceCover.F_cast
#print axioms SparseHalfSuite.PieceCover.F_mono
#print axioms SparseHalfSuite.PieceCover.F_nonneg
#print axioms SparseHalfSuite.PieceCover.exclude
#print axioms SparseHalfSuite.PieceCover.enclosure
