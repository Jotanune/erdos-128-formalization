import Main_DensityBernsteinNumerators
import Main_DensityBernsteinWindows
import Main_DensityPurchasesEliminate
namespace SparseHalfSuite.DensityWindow
noncomputable section

def Band (mode : Bool) (p : ℝ) : Prop :=
  if mode then 1243/10000≤p ∧ p≤13/100 else 13/100≤p ∧ p≤7/50

theorem band_bounds {mode : Bool} {p : ℝ} (domain : Band mode p) :
    843/10000≤p-cap mode p ∧ cap mode p≤52/1243 := by
  cases mode with
  | false => norm_num [Band,cap] at domain ⊢;linarith only [domain.1]
  | true => norm_num [Band,cap] at domain ⊢;constructor <;> linarith only [domain.1,domain.2]

theorem scalar_screen {mode : Bool} {p x a h s n b J j u C z d v : ℝ}
    (domain : Band mode p) (xp : 0<x) (hp : 0<h) (sp : 0<s) (room : h≤a)
    (trace : x*a=p-cap mode p) (xh : x+h=1/2) (asum : a+s=1/2) (res : n=s+h)
    (mass : p=u+j+C) (budget : u+j≤cap mode p) (u0 : 0≤u)
    (d0 : 0≤d) (vmin : h/n*(1-h/n)-1/48≤v) (saving : (v/11)*(J-n^2/30)≤d)
    (p1 : b≤j-h*(j-J)/a) (p2 : b+d≤j*s/n-h*J*s/n^2)
    (e1 : b≤u+h*z/a) (e2 : b+d≤u+(h/n)^2*J+h*(C-z)/n) : b<T := by
  by_contra! fail
  let i:=cap mode p
  let G:=1-x+h+h^2/s
  let B0:=i/2+h*p
  let F:=2*T*G-B0
  let J0:=2*(1-a/h)*(B0-T*G)+a*T/h
  have ap:=hp.trans_le room
  have np : 0<n:=by linarith
  have shore : 1-x=a+n:=by linarith
  have small : x≤1/2:=by linarith
  have lim:=band_bounds domain
  have dpos:=div_nonneg (mul_nonneg (sq_nonneg n) d0) sp.le
  have p1':=fail.trans p1
  obtain ⟨left,right⟩:=eliminate (y:=1-x) hp sp room asum res shore p1' ((add_le_add_right fail d).trans p2)
    (fail.trans e1) ((add_le_add_right fail d).trans e2)
  change 2*T*G+2*n^2*d/s≤j at left
  change T*G+j/2+n^2*d/s≤(1-x)*(u+j)+h*C at right
  have value : (1-x)*(u+j)+h*C=(u+j)/2+h*p := by rw [mass,show x=1/2-h by linarith only [xh]];ring
  have budget' : (u+j)/2+h*p≤B0:=by dsimp [B0,i];linarith only [budget]
  rw [value] at right
  have upper:=right.trans budget'
  have twice : 2*n^2*d/s=2*(n^2*d/s) := by ring
  rw [twice] at left
  have base : F+2*n^2*d/s≤0:=by dsimp [F];rw [twice];linarith only [upper,left]
  have lowJ : J0≤J:=residual_lower hp room p1' (by linarith only [upper,dpos])
  have xx : 17/50≤x := by
    by_contra! bad
    have low:=low_trace_interval (h:=h) xp ap sp bad.le (trace.symm ▸ lim.1) (by linarith only [xh]) (by linarith only [asum])
    change 52/1243<2*T*G at low
    linarith only [low,lim.2,budget,u0,left,dpos]
  obtain ⟨a0,a1⟩:=signs_at_trace (n:=n) xp hp sp trace (by linarith only [xh]) (y:=1-x) rfl
    (by linarith only [asum]) (by linarith only [shore])
  change A0 x p (cap mode p)=x*s*F at a0
  change A1 x p (cap mode p)=264*x^3*h*(x*s)^2*(F+(2/11)*(h-n^2/(48*s))*(J0-n^2/30)) at a1
  have f0 : F≤0:=by rw [twice] at base;linarith only [base,dpos]
  have nonpos : A0 x p (cap mode p)≤0:=a0.trans_le (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg xp.le sp.le) f0)
  cases mode with
  | false =>
    exact (not_lt_of_ge nonpos) (explicit_rectangles xx small domain.1 domain.2)
  | true =>
    rcases diluted_rectangles xx small domain.1 domain.2 with positive | ⟨ml,mh,positive⟩
    · exact (not_lt_of_ge nonpos) positive
    have gate:=central_guard (h:=h) (s:=s) xp ap np ml mh domain.2 trace (by linarith only [xh]) (by linarith only [asum])
      (by linarith only [shore])
    have negative:=corrected_obstruction np sp res gate vmin lowJ saving d0 base
    exact (not_lt_of_ge (a1.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) negative))) positive

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.band_bounds
#print axioms SparseHalfSuite.DensityWindow.scalar_screen
