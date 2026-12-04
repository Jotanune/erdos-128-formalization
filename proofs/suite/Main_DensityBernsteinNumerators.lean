import Main_DensityBernstein
namespace SparseHalfSuite.DensityWindow
noncomputable section

theorem signs_at_trace {x p i a h y s n : ℝ} (_xp : 0<x) (hp : 0<h) (sp : 0<s)
    (trace : x*a=p-i) (hm : h=1/2-x) (ym : y=1-x) (sm : s=1/2-a) (nm : n=y-a) :
    let G:=y+h+h^2/s
    let B0:=i/2+h*p
    let F:=2*T*G-B0
    let J0:=2*(1-a/h)*(B0-T*G)+a*T/h
    A0 x p i=x*s*F ∧
    A1 x p i=264*x^3*h*(x*s)^2*(F+(2/11)*(h-n^2/(48*s))*(J0-n^2/30)) := by
  intro G B0 F J0
  have smul : S x p i=x*s := by unfold S;rw [←trace,sm];ring
  have nmul : N x p i=x*n := by unfold N;rw [←trace,nm,ym];ring
  have bmul : B x p i=B0 := by dsimp [B,B0];rw [hm]
  have hmul : H x p i=(x*s)*G := by
    unfold H;rw [smul,←ym,←hm];dsimp [G];field_simp;ring
  have a0 : A0 x p i=x*s*F := by unfold A0;rw [hmul,bmul,smul];dsimp [F];ring
  have uu : U x p i=x^2*h*(x*s)*(J0-n^2/30) := by
    unfold U;rw [hmul,bmul,smul,nmul,←hm,←trace];dsimp [J0];field_simp;ring
  refine ⟨a0,?_⟩
  unfold A1;rw [smul,nmul,a0,uu,←hm];field_simp;ring

theorem low_trace_interval {x a h s : ℝ} (_xp : 0<x) (ap : 0<a) (sp : 0<s)
    (xl : x≤17/50) (ma : 843/10000≤x*a) (hm : h=1/2-x) (sm : s=1/2-a) :
    52/1243<2*T*((1-x)+h+h^2/s) := by
  have ma' : (843/3400:ℝ)≤a := by nlinarith only [ma,mul_le_mul_of_nonneg_right xl ap.le]
  have su : s≤1/2-843/3400:=by linarith only [sm,ma']
  have hh : 4/25≤h:=by linarith only [xl,hm]
  have den : (0:ℝ)<1/2-843/3400:=by norm_num
  have frac : (4/25)^2/(1/2-843/3400)≤h^2/s := by
    calc
      _ ≤ h^2/(1/2-843/3400) := (div_le_div_iff_of_pos_right den).mpr (pow_le_pow_left₀ (by norm_num) hh 2)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg h) sp su
  unfold T;nlinarith only [frac,xl,hm]

theorem central_guard {x p a h s n : ℝ} (_xp : 0<x) (ap : 0<a) (np : 0<n)
    (xl : 37/100≤x) (xh : x≤21/50) (ph : p≤13/100) (trace : x*a=p-cap true p)
    (hm : h=1/2-x) (sm : s=1/2-a) (nm : n=1-x-a) :
    0<h-n^2/(48*s) := by
  have aa : a<1/4 := by
    unfold cap at trace;simp only [if_true] at trace
    nlinarith only [ph,trace,mul_le_mul_of_nonneg_right xl ap.le]
  have ss : 1/4<s:=by linarith
  have hh : 2/25≤h:=by linarith
  have nn : n≤63/100:=by linarith
  have sq := pow_le_pow_left₀ np.le nn 2
  have den : 0<48*s:=by linarith
  apply sub_pos.mpr
  apply (div_lt_iff₀ den).mpr
  nlinarith only [sq,mul_le_mul_of_nonneg_right hh den.le,ss]

theorem corrected_obstruction {n h s J J0 d v F : ℝ} (np : 0<n) (sp : 0<s)
    (res : n=s+h) (g : 0<h-n^2/(48*s)) (vmin : h/n*(1-h/n)-1/48≤v)
    (lowJ : J0≤J) (saving : (v/11)*(J-n^2/30)≤d) (d0 : 0≤d)
    (base : F+2*n^2*d/s≤0) :
    F+(2/11)*(h-n^2/(48*s))*(J0-n^2/30)≤0 := by
  have mulv : (n^2/s)*(h/n*(1-h/n)-1/48)=h-n^2/(48*s) := by
    field_simp;rw [res];ring
  have ns : 0<n^2/s:=div_pos (sq_pos_of_pos np) sp
  have f0 : F≤0:=by linarith only [base,div_nonneg (mul_nonneg (by positivity : 0≤2*n^2) d0) sp.le]
  by_cases neg : J0≤n^2/30
  · have := mul_nonpos_of_nonneg_of_nonpos g.le (sub_nonpos.mpr neg)
    linarith only [f0,this]
  have delta : 0≤J-n^2/30:=by linarith
  have step1 := mul_le_mul_of_nonneg_left (sub_le_sub_right lowJ (n^2/30)) g.le
  have step2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vmin ns.le) delta
  rw [mulv] at step2
  have step3 := mul_le_mul_of_nonneg_left saving ns.le
  have B : F+2*(n^2/s)*d≤0 := by convert base using 1;ring
  nlinarith only [step1,step2,step3,B]

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.signs_at_trace
#print axioms SparseHalfSuite.DensityWindow.low_trace_interval
#print axioms SparseHalfSuite.DensityWindow.central_guard
#print axioms SparseHalfSuite.DensityWindow.corrected_obstruction
