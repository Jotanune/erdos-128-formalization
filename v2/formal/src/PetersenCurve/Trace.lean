import PetersenCurve.Base

/- Four actual half selections from a common trace. -/
namespace L128.PetersenCurve
open Erdos128 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {x y T h a n s : ℝ}

structure Sides (w X Y : V → ℝ) (x y : ℝ) : Prop where
  left : ∀ v, 0 ≤ X v
  right : ∀ v, 0 ≤ Y v
  join : ∀ v, X v + Y v = w v
  first : ∑ v, X v = x
  second : ∑ v, Y v = y

theorem sides (hw : Normalized w) (S : Set V) :
    Sides w (restricted w S) (restricted w Sᶜ) (setMass w S) (setMass w Sᶜ) := by
  refine ⟨restricted_nn hw _,restricted_nn hw _,?_,rfl,rfl⟩
  intro v
  by_cases hv : v ∈ S <;> simp [restricted,hv]

theorem Sides.xy (d : Sides w X Y x y) (hw : Normalized w) : y = 1-x := by
  rw [←d.first,←d.second]
  have hs : ∑ i, (X i + Y i) = 1 := by simp only [d.join,hw.2]
  rw [sum_add_distrib] at hs
  linarith only [hs]

theorem Sides.upper (d : Sides w X Y x y) (v : V) : Y v ≤ w v :=
  (le_add_of_nonneg_left (d.left v)).trans (d.join v).le

theorem Sides.scaled (d : Sides w X Y x y) (hNo : NoCheapHalf G w T) (hy : 1/2 ≤ y) :
    4*y^2*T ≤ energy G Y :=
  scale hNo d.right d.upper d.second hy

theorem Sides.buy (d : Sides w X Y x y) (hNo : NoCheapHalf G w T)
    (hy : 1/2 ≤ y) (hx : 0 ≤ x) (hh : h=1/2-x) (hp : 0 ≤ h) :
    y^2*T ≤ y^2*energy G X + y*h*interaction G X Y + h^2*energy G Y :=
  fill hNo d.left d.right (fun v => (d.join v).le) d.second hp (by linarith)
    (by linarith) (by rw [d.first,hh];ring)

theorem trace_lt (d : Sides w X Y x y) (hNo : NoCheapHalf G w T) (hT : 0 < T)
    (p : Split G Y A Z a n) : a<1/2 := by
  by_contra! h
  have he := scale hNo p.left
    (fun v => (le_add_of_nonneg_right (p.right v)).trans ((p.join v).le.trans (d.upper v))) p.massA h
  rw [p.indep] at he
  have : 0<a := by linarith
  exact not_lt.mpr he (by positivity)

/-- The four inequalities are obtained before averaging, from these
    two withdrawals and these two purchases on the smaller side. -/
structure Offers (T a h s n j J q C K : ℝ) : Prop where
  takeA : a*T ≤ (a-h)*j+h*J
  takeZ : n^2*T ≤ s*n*j-h*s*J
  addA : a*T ≤ a*q+h*K
  addZ : n^2*T ≤ n^2*q+n*h*(C-K)+h^2*J

theorem offers (d : Sides w X Y x y) (hNo : NoCheapHalf G w T)
    (p : Split G Y A Z a n) (hh : h=1/2-x) (hp : 0<h)
    (hs : s=1/2-a) (hu : 0<s) (hn : n=s+h) (ha : h ≤ a) :
    Offers T a h s n (energy G Y) (energy G Z) (energy G X)
      (interaction G X Y) (interaction G X A) := by
  have hna : 0 < a := hp.trans_le ha
  have hnn : 0 < n := by linarith
  have pay : interaction G A Z = energy G Y - energy G Z := by
    rw [p.total];ring
  have fee : interaction G X Z = interaction G X Y - interaction G X A := by
    have H := interaction_shift G X A Z 1
    simp only [one_mul,p.join] at H
    linarith only [H]
  have sum (v:V) := (p.join v).le.trans (d.upper v)
  constructor
  · have h₁ := fill hNo p.right p.left (fun v => (add_comm _ _).le.trans (sum v))
      p.massA (sub_nonneg.mpr ha) (sub_le_self _ hp.le) hna
      (by rw [p.massB];linarith only [hs,hn])
    rw [interaction_symm,pay,p.indep] at h₁
    apply (mul_le_mul_left hna).mp
    linarith only [h₁]
  · have h₂ := fill hNo p.left p.right sum p.massB hu.le (by linarith) hnn
      (by rw [p.massA];linarith only [hs])
    rw [pay,p.indep,hn] at h₂
    rw [hn]
    linarith only [h₂]
  · have h₃ := fill hNo d.left p.left
      (fun v => (add_le_add le_rfl ((le_add_of_nonneg_right (p.right v)).trans
        (p.join v).le)).trans (d.join v).le)
      p.massA hp.le ha hna (by rw [d.first];linarith only [hh])
    rw [p.indep] at h₃
    apply (mul_le_mul_left hna).mp
    linarith only [h₃]
  · have h₄ := fill hNo d.left p.right
      (fun v => (add_le_add le_rfl ((le_add_of_nonneg_left (p.left v)).trans
        (p.join v).le)).trans (d.join v).le)
      p.massB hp.le (by linarith) hnn (by rw [d.first];linarith only [hh])
    rwa [fee] at h₄

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.offers

