import R3_IntervalSound
namespace R3Range
open E
def modeBox (j : Fin 4) : Box := ![(-655/10000,-652/10000),(-1613/10000,-1610/10000),
     (5719/10000,5722/10000),(-10002/10000,-9998/10000)] j
def regionalGap : E :=
  let a:=var 0; let b:=var 1; let c:=var 2; let d:=var 3
  let m:=ab (lit (1/18)*(lit 8*a+lit 4*b+lit 4*c+lit 2*d))
  let p:=lit (48/324)
  let e:=lit (1/324)*(lit 12*a*a+lit 8*a*b+lit 8*a*c+lit 4*b*b+lit 8*b*c+lit 8*c*d)
  lit 2*p+lit 2*e+lit 4*p*m+lit (-8*27/1000)*(lit 1+m)*(lit 1+m)
def slab (k : ℕ) : Box := ((k:ℚ)/32,(k+1:ℚ)/32)
def hull (k : ℕ) (j : Fin 4) := clipB (prod (slab k) (modeBox j))
theorem checks : (List.range 1025).all (fun k => decide (0<(bounds (hull k) regionalGap).1))=true := by native_decide
theorem finiteScale (z : Fin 4 → ℝ) (hz : ∀j, In (modeBox j) (z j)) (t : ℝ) (t0 : 0≤t) (th : t≤32) :
    0<val (fun j => clip (t*z j)) regionalGap := by
  let k := ⌊32*t⌋₊
  have k0 : (k:ℝ)≤32*t := Nat.floor_le (by positivity)
  have k1 : 32*t<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have ks : k<1025 := by exact_mod_cast (show (k:ℝ)<1025 by linarith)
  have tb : In (slab k) t := by unfold In slab;push_cast;constructor <;> linarith
  have a := sound regionalGap (fun j => clip_sound (prod_sound tb (hz j)))
  have l := (List.all_eq_true.mp checks) k (List.mem_range.mpr ks)
  have q : (0:ℚ)<(bounds (hull k) regionalGap).1 := of_decide_eq_true l
  exact lt_of_lt_of_le (by exact_mod_cast q) a.1

theorem saturation (x t : ℝ) (h : 32≤t) (s : 1≤32*x ∨ 32*x≤ -1) :
    clip (t*x)=clip (32*x) := by
  rcases s with pos|neg
  · have x0 : 0≤x := by linarith
    have H := mul_le_mul_of_nonneg_right h x0
    simp [clip,min_eq_left (le_trans pos H),min_eq_left pos]
  · have x0 : x≤0 := by linarith
    have H := mul_le_mul_of_nonpos_right h x0
    have tc := le_trans H neg
    simp [clip,min_eq_right (show t*x≤1 by linarith),min_eq_right (show 32*x≤1 by linarith),
      max_eq_left tc,max_eq_left neg]

theorem allScales (z : Fin 4 → ℝ) (hz : ∀j, In (modeBox j) (z j)) (t : ℝ) (t0 : 0≤t) :
    0<val (fun j => clip (t*z j)) regionalGap := by
  rcases le_total t 32 with small|large
  · exact finiteScale z hz t t0 small
  · have same (j : Fin 4) : clip (t*z j)=clip (32*z j) := by
      apply saturation _ _ large
      have hh := hz j
      fin_cases j
      · right
        change 32*z 0 ≤ -1
        norm_num [modeBox,In] at hh
        linarith [hh.2]
      · right
        change 32*z 1 ≤ -1
        norm_num [modeBox,In] at hh
        linarith [hh.2]
      · left
        change 1 ≤ 32*z 2
        norm_num [modeBox,In] at hh
        have H : (5719/10000:ℝ)≤z 2 := hh.1
        linarith only [H]
      · right
        change 32*z 3 ≤ -1
        norm_num [modeBox,In] at hh
        have H : z 3 ≤ -(4999/5000:ℝ) := hh.2
        linarith only [H]
    simpa only [same] using (finiteScale z hz 32 (by norm_num) le_rfl)
#print axioms allScales
end R3Range
