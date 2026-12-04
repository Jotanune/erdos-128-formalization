import Main_CheapCuts
namespace SparseHalfSuite.CheapHistorical
noncomputable section

abbrev tau : ℝ := 23/1000
abbrev cap : ℝ := 3/80

theorem light_impossible {x i C : ℝ} (low : 9/25≤x) (high : x<1/2)
    (budget : i≤cap) (light : C≤x*(1/2-x))
    (lottery : tau≤(i+2*(1/2-x)*(i+C))/(2*(1+2*(1/2-x))^2)) : False := by
  let h:=1/2-x
  let y:=1-x
  have hp : 0<h := by dsimp [h];linarith
  have yp : 0<y := by dsimp [y];linarith
  have eq : 1+2*h=2*y := by dsimp [h,y];ring
  have bound := (le_div_iff₀ (by positivity : 0<2*(1+2*h)^2)).mp lottery
  rw [eq] at bound
  have c := mul_le_mul_of_nonneg_left light hp.le
  have b := mul_le_mul_of_nonneg_left budget yp.le
  change _≤h*(x*h) at c
  have identity : i+2*h*(i+C)=2*y*i+2*h*C := by dsimp [h,y];ring
  rw [identity] at bound
  by_cases small : x≤3/8
  · have a : h≤7/50 := by dsimp [h];linarith
    have d : 5/8≤y := by dsimp [y];linarith
    have f := mul_le_mul small (pow_le_pow_left₀ hp.le a 2) (sq_nonneg h) (by norm_num)
    have g := mul_nonneg (sub_nonneg.mpr d) (show 0≤8*tau*(y+5/8)-2*cap by dsimp [tau,cap];linarith)
    dsimp [tau,cap] at *
    nlinarith only [bound,c,b,f,g]
  · have factor:=mul_nonneg (show 0≤x-3/8 by linarith) (show 0≤x-1/5 by linarith)
    have cov : x*h≤(3/40)*y := by dsimp [h,y];nlinarith only [factor]
    have q:=mul_le_mul_of_nonneg_left cov hp.le
    have algebra : 2*y*cap+2*h*((3/40)*y)=4*cap*y^2 := by dsimp [h,y,cap];ring
    have strict := mul_pos (show 0<8*tau-4*cap by norm_num) (sq_pos_of_pos yp)
    dsimp [tau,cap] at *
    nlinarith only [bound,c,b,q,algebra,strict]

/-- On the intermediate interval the tangent at a=3/10 separates both purchases. -/
theorem middle_impossible {x a m j : ℝ} (low : 9/25≤x) (high : x≤3/8) (short : a<1/2)
    (mm : m≤a) (paid : j≤cap)
    (pure : 2*tau*(1-x+(1/2-x)+(1/2-x)^2/(1/2-a))≤j)
    (mixed : 2*tau*(1-x+(1/2-x)+(1/2-x)^2/(1/2-a))≤(1-x)*cap+(1/2-x)*x*m) : False := by
  let h:=1/2-x
  have hp : 1/8≤h := by dsimp [h];linarith
  have hm : h≤7/50 := by dsimp [h];linarith
  have h0 : 0<h := by linarith
  have den : 0<1/2-a := by linarith
  have fact : 1/(1/2-a)-(5+25*(a-3/10))=25*(a-3/10)^2/(1/2-a) := by
    generalize eq : (1/2:ℝ)-a=s at den ⊢
    field_simp [den.ne'];rw [←eq];ring
  have tangent : 5+25*(a-3/10)≤1/(1/2-a) := by linarith only [fact,show 0≤25*(a-3/10)^2/(1/2-a) by positivity]
  have line:=mul_le_mul_of_nonneg_left tangent (show 0≤2*tau*h^2 by positivity)
  have f:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) hp 2
  change 2*tau*(1-x+h+h^2/(1/2-a))≤j at pure
  change 2*tau*(1-x+h+h^2/(1/2-a))≤(1-x)*cap+h*x*m at mixed
  have expand : 2*tau*(1-x+h+h^2/(1/2-a))=2*tau*(1-x+h)+2*tau*h^2*(1/(1/2-a)) := by ring
  rw [expand] at pure mixed
  by_cases right : 3/10≤a
  · have positive:=mul_nonneg (sub_nonneg.mpr right) (sq_nonneg h)
    dsimp [tau,cap] at *
    nlinarith only [line,pure,paid,positive,f,high,hp]
  · have slope : 0≤h*x-50*tau*h^2 := by
      have q := mul_nonneg h0.le (show 0≤x-50*tau*h by dsimp [tau];linarith)
      nlinarith only [q]
    have order:=mul_nonneg slope (show 0≤3/10-a by linarith)
    have mm':=mul_le_mul_of_nonneg_left mm (mul_nonneg h0.le (by linarith : 0≤x))
    have gap : (1-x)*cap+h*x*(3/10)<2*tau*(1-x+h+5*h^2) := by
      have var := mul_nonneg (show 0≤h-1/8 by linarith) (show 0≤h-1/8 by linarith)
      dsimp [h,tau,cap] at *;nlinarith only [high,var]
    nlinarith only [line,mixed,mm',order,gap]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.light_impossible
#print axioms SparseHalfSuite.CheapHistorical.middle_impossible
