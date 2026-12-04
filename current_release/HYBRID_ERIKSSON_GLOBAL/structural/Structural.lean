import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace HybridStructure
/-- Nonnegative remainder for the order of the two prices. -/
theorem buyCheapest {g h t a r : ℝ} (p : g ≤ h) (s : t ≤ a) :
    g*a+h*(r-a) ≤ g*t+h*(r-t) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr s)]

/-- Choosing the larger orilla first wins whenever both must be used. -/
theorem largerFirst {m n q : ℝ} (mn : n ≤ m) (mass : q ≤ m+n) :
    m*(q-m) ≤ n*(q-n) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr mn) (sub_nonneg.mpr mass)]

/-- If x+y=q and x<=m, y<=n, then x*y>=m*(q-m)
whenever m dominates n and x is the larger of the two occupied masses. -/
theorem blockProduct {m q x y : ℝ} (total : x+y=q) (xm : x≤m) (ym : y≤m) :
    m*(q-m) ≤ x*y := by
  rw [← total]
  nlinarith only [mul_nonneg (sub_nonneg.mpr xm) (sub_nonneg.mpr ym)]

theorem greedyQuota {r n₁ n₂ : ℝ} (hr : 0≤r) (h₁ : 0≤n₁) (h₂ : 0≤n₂)
    (ht : r≤n₁+n₂) :
    0≤min r n₁ ∧ min r n₁≤n₁ ∧
    0≤max 0 (r-n₁) ∧ max 0 (r-n₁)≤n₂ ∧ min r n₁+max 0 (r-n₁)=r := by
  rcases le_total r n₁ with h | h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    exact ⟨hr,h,le_rfl,h₂,add_zero _⟩
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    exact ⟨h₁,le_rfl,sub_nonneg.mpr h,by linarith,by ring⟩

theorem transferMass (x y p t : ℝ) :
    x*(p+t*y)+y*(p-t*x)=p*(x+y) := by ring

theorem centeredGain (c a b p t : ℝ) :
    (c*(p+t*b)*(p-t*a)+c*(p-t*b)*(p+t*a))/2 =
    c*p^2-t^2*a*b*c := by ring

theorem endpointGain {a b p h k c : ℝ} :
    k*((p+h*b)*(p-h*a)*c)+h*((p-k*b)*(p+k*a)*c) =
    (h+k)*(p^2*c-h*k*a*b*c) := by ring

theorem residualArms (s a b e g : ℝ) :
    (1-s)*(s*a+s^2*e-g)+s*((1-s)*b+(1-s)^2*e-g) =
    s*(1-s)*(a+b+e)-g := by ring

theorem noShared {V : Type} (adj : V → V → Prop)
    (tri : ∀ a b c, adj a b → adj a c → adj b c → False)
    {a v w : V} (hv : adj a v) (hw : adj a w) : ¬ adj v w :=
  fun h => tri a v w hv hw h

theorem coordinateBound {M A B r z : ℝ} (hM : M<1)
    (hA : A≤M) (hB : 0≤B) (hR : r=1-A-B)
    (hz : z*r=1/2-A) (hz0 : 0≤z) :
    (1/2-M)≤(1-M)*z := by
  have hzz : z*(1-A)≥1/2-A := by
    rw [hR] at hz
    nlinarith only [hz,mul_nonneg hz0 hB]
  by_cases hh : z≤1
  · nlinarith only [hzz,mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hh)]
  · have hpos : 0 < 1-M := sub_pos.mpr hM
    nlinarith only [mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr (le_of_not_ge hh))]

theorem squareRetraction (p s d t : ℝ) :
    ((p+s*d)*t+(p-s*d)*t)/2=p*t := by ring

theorem blockFloor {x y m g e : ℝ} (hm : 0<m) (hg : 0≤g)
    (hx : x≤m) (hy : y≤m) (he : 0≤e) (eq : m*e=g*x*y) :
    g*max 0 (x+y-m)≤e := by
  by_cases h : x+y≤m
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    exact he
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    have v := mul_le_mul_of_nonneg_left (blockProduct (q:=x+y) rfl hx hy) hg
    apply le_of_mul_le_mul_left (a:=m)
    · nlinarith only [v,eq]
    · exact hm

theorem twoBlockOptimal {d n g h u v : ℝ} (g0 : 0≤g) (hg : g≤h)
    (v0 : 0≤v) (un : u≤n) (delivery : d≤u+v) :
    g*min d n + h*max 0 (d-n) ≤ g*u+h*v := by
  have h0 := le_trans g0 hg
  rcases le_total d n with dn | nd
  · rw [min_eq_left dn,max_eq_left (sub_nonpos.mpr dn),mul_zero,add_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) v0,
      mul_nonneg g0 (sub_nonneg.mpr delivery)]
  · rw [min_eq_right nd,max_eq_right (sub_nonneg.mpr nd)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr un),
      mul_nonneg h0 (sub_nonneg.mpr delivery)]

theorem varianceEnvelope {l h x : ℝ} (hl : -l≤x) (hh : x≤h) :
    x^2 ≤ (h-l)*x+h*l := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]

theorem residualBudget {B P C s G : ℝ} (pc : 0≤P-C)
    (h : B≤s*(1-s)*(P-C)-G) : 4*B≤P-C-4*G := by
  nlinarith only [mul_nonneg (sq_nonneg (2*s-1)) pc,h]

theorem outsideDiscount {B P C s r t a b e : ℝ} (pc : 0≤P-C)
    (h : B≤s*(1-s)*(P-C)-r^2*a*b*e) (hab : 0≤a*b*e)
    (ht : 0≤t) (htr : t≤r) :
    4*B≤P-C-4*t^2*a*b*e := by
  have hr : 0≤r := le_trans ht htr
  have hp := mul_nonneg (sub_nonneg.mpr htr) (add_nonneg hr ht)
  have hs : 0≤r^2-t^2 := by nlinarith only [hp]
  have g := mul_nonneg hs hab
  nlinarith only [residualBudget pc h,g]

/-- A degree-two lower envelope for the optimal centered residual gain,
so a matching-rooted consequence uses only six sites. -/
theorem tangentSix {K k c s : ℝ} (K0 : 0≤K) (c0 : 0≤c)
    (hk : 2*K*k≤s^2) :
    K*(2*k*c-k^2) ≤ min (s^2*c) (K*c^2) := by
  apply le_min
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hk) c0,
      mul_nonneg K0 (sq_nonneg k)]
  · nlinarith only [mul_nonneg K0 (sq_nonneg (c-k))]

/-- Exchange between two independent classes. -/
theorem concaveChord (a b c lo hi t : ℝ)
    (ha : a≤0) (ht : 0≤t) (ht' : t≤1) :
    (1-t)*(a*lo^2+b*lo+c)+t*(a*hi^2+b*hi+c) ≤
      a*((1-t)*lo+t*hi)^2+b*((1-t)*lo+t*hi)+c := by
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) ht)
      (sub_nonneg.mpr ht')) (sq_nonneg (lo-hi))]
theorem degreeBoxProducts {a b d e : ℝ} (hd0 : a≤d) (hd1 : d≤b)
    (he0 : a≤e) (he1 : e≤b) :
    0≤(d-a)*(e-a) ∧ 0≤(d-a)*(b-e) ∧ 0≤(b-d)*(b-e) :=
  ⟨mul_nonneg (sub_nonneg.mpr hd0) (sub_nonneg.mpr he0),
    mul_nonneg (sub_nonneg.mpr hd0) (sub_nonneg.mpr he1),
    mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr he1)⟩

end HybridStructure
#print axioms HybridStructure.buyCheapest
#print axioms HybridStructure.largerFirst
#print axioms HybridStructure.blockProduct
#print axioms HybridStructure.greedyQuota
#print axioms HybridStructure.centeredGain
#print axioms HybridStructure.residualBudget
#print axioms HybridStructure.concaveChord
#print axioms HybridStructure.blockFloor
#print axioms HybridStructure.twoBlockOptimal
#print axioms HybridStructure.outsideDiscount
#print axioms HybridStructure.noShared
#print axioms HybridStructure.varianceEnvelope
#print axioms HybridStructure.tangentSix



#print axioms HybridStructure.degreeBoxProducts
