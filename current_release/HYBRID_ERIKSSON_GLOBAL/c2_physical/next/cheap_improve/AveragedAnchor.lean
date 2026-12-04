import BiasedGraph
import CompletedAnchor
open Finset CheapCutTwoRoots R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts
variable {I : Type} [Fintype I]

theorem anchored_average (p q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    {r t h K μ z c c₀ : ℝ} (pos:0<z) (h0:0≤h) (k0:0≤K) (low:c≤c₀)
    (d0:∀ v,0≤degrees q A v) (den:E2 q A=r)
    (site:∀ v,c₀*degrees q A v+max 0 (t-degrees q A v)/z*
      (c₀-q.E (coverage p A)-h*(μ-z*K*(1-degrees q A v)))≤
      q.E (fun u=>A v u*coverage p A u)) :
    let η:=q.E (fun v=>max 0 (t-degrees q A v))
    let P:=max 0 (q.E (coverage p A)-c+h*(μ-z*K*(1-t)))
    p.E (defect q A)≤r*(1-2*c)+2*η*P/z := by
  intro η P
  let d:=degrees q A
  let W:=coverage p A
  have point (v:I):c*d v-(max 0 (t-d v))*(P/z)≤q.E (fun u=>A v u*W u) := by
    have bill:=site v
    change c₀*d v+max 0 (t-d v)/z*(c₀-q.E W-h*(μ-z*K*(1-d v)))≤_ at bill
    have base:=mul_le_mul_of_nonneg_right low (d0 v)
    by_cases small:d v≤t
    · have a:=mul_nonneg (mul_nonneg h0 (mul_nonneg pos.le k0)) (sub_nonneg.mpr small)
      have bound: -P≤c₀-q.E W-h*(μ-z*K*(1-d v)) := by
        have n:=le_max_right 0 (q.E W-c+h*(μ-z*K*(1-t)))
        change q.E W-c+h*(μ-z*K*(1-t))≤P at n
        nlinarith only [a,n,low]
      have m:=mul_le_mul_of_nonneg_left bound (div_nonneg (le_max_left 0 (t-d v)) pos.le)
      have id:max 0 (t-d v)/z*(-P)= -(max 0 (t-d v)*(P/z)) := by ring
      rw [id] at m
      linarith only [m,bill,base]
    · have nil:max 0 (t-d v)=0:=max_eq_left (sub_nonpos.mpr (le_of_not_ge small))
      simp only [nil,zero_div,zero_mul,add_zero,sub_zero] at bill ⊢
      exact base.trans bill
  have tot:=q.mono point
  have mean:q.E d=r:=den
  change q.E (fun v=>c*d v-max 0 (t-d v)*(P/z))≤E2 q (fun v u=>A v u*W u) at tot
  rw [q.sub,q.scale,q.scaleR,mean,(weighted_end q A sy W).1] at tot
  have avg:p.E (fun b=>q.E (fun v=>d v*A b v))=q.E (fun v=>d v*W v) := by
    rw [p.swapE q];simp only [Law.scale];rfl
  have df:=p.cong (defect_id q A sy)
  rw [p.sub,p.const,p.scale,den,avg] at df
  change c*r-η*(P/z)≤q.E (fun v=>d v*W v) at tot
  rw [df,show 2*η*P/z=2*(η*(P/z)) from by ring];nlinarith only [tot]

variable [DecidableEq I]
theorem anchor_normalize (A:M I) (sy:∀ v z,A v z=A z v) (p q:Law I) (X:V I)
    {x y T:ℝ} (xp:0<x) (yp:1/2<y) (xw:∀ v,X v=x*p.w v)
    (tr:R4Sphere.TF A) (xm:∑ v,X v=1-y) (bad:T≤beta A (fun v=>X v+y*q.w v)) (v:I) :
    let t:=1-1/(2*y)
    let z:=1/(2*y)
    let c:=((T-energy A X)/y^2)/t*y/x
    let d:=degrees q A v
    c*d+max 0 (t-d)/z*(c-q.E (coverage p A)-(y/x)*(energy A q.w-z*(4*T)*(1-d)))≤
      q.E (fun u=>A v u*coverage p A u) := by
  intro t z c d
  have y0:0<y:=by linarith
  have x0 v:0≤X v:=by rw [xw];exact mul_nonneg xp.le (p.nn _)
  have pay:=physical_completed_anchor A tr X q.w x0 ⟨q.nn,q.mass⟩ yp xm bad v
  have line (u:I):row A X u=x*coverage p A u := by
    change (∑ b,A u b*X b)=x*(∑ b,p.w b*A b u)
    rw [mul_sum];apply sum_congr rfl;intro b _;rw [xw,sy u b];ring
  have e1:form A q.w X=x*q.E (coverage p A) := by
    change (∑ u,q.w u*row A X u)=x*(∑ u,q.w u*coverage p A u)
    rw [mul_sum];apply sum_congr rfl;intro u _;rw [line];ring
  have e2:form A (neighborMass A q.w v) X=x*q.E (fun u=>A v u*coverage p A u) := by
    change (∑ u,(A v u*q.w u)*row A X u)=x*(∑ u,q.w u*(A v u*coverage p A u))
    rw [mul_sum];apply sum_congr rfl;intro u _;rw [line];ring
  have neq:(∑ u,neighborMass A q.w v u)=d := by apply sum_congr rfl;intro u _;dsimp [neighborMass];ring
  let c₀:=((T-energy A X)/y^2)/t
  change c₀*(∑ u,neighborMass A q.w v u)+max 0 (t-∑ u,neighborMass A q.w v u)/z*
    (c₀-form A q.w X/y-energy A q.w+z*4*T*(1-∑ u,neighborMass A q.w v u))≤form A (neighborMass A q.w v) X/y at pay
  rw [neq,e1,e2] at pay
  have h:=mul_le_mul_of_nonneg_left pay (div_nonneg y0.le xp.le)
  have one (a b k e m d₀:ℝ) :
      (a*y/x)*d₀+k*(a*y/x-b-y/x*(e-m)) =
      (y/x)*(a*d₀+k*(a-x*b/y-e+m)) := by field_simp [xp.ne',y0.ne'];ring
  have two (a:ℝ):(y/x)*(x*a/y)=a := by field_simp;ring
  rw [two] at h
  have ident:=one c₀ (q.E (coverage p A)) (max 0 (t-d)/z) (energy A q.w) (z*(4*T)*(1-d)) d
  change c₀*y/x*d+max 0 (t-d)/z*(c₀*y/x-q.E (coverage p A)-y/x*(energy A q.w-z*(4*T)*(1-d)))≤_
  rw [ident]
  simpa only [mul_assoc] using h
end CheapDiscount
#print axioms CheapDiscount.anchored_average
#print axioms CheapDiscount.anchor_normalize


