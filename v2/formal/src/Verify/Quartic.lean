import Verify.Bernstein

/-! Integer Bernstein subdivision in degree at most four. The five stored
entries include the binomial factors. Scaling both children by 16 makes
every operation integral. In the right child the interval is reversed. -/
namespace L128.Quartic
set_option maxHeartbeats 1500000

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

namespace Coeff

def signs (p : Coeff) : Bool :=
  decide (0 ≤ p.a) && decide (0 ≤ p.b) && decide (0 ≤ p.c) &&
    decide (0 ≤ p.d) && decide (0 ≤ p.e)

def flip (p : Coeff) : Coeff := ⟨p.e,p.d,p.c,p.b,p.a⟩

def half (p : Coeff) : Coeff :=
  ⟨16*p.a,8*(4*p.a+p.b),4*(6*p.a+3*p.b+p.c),
   2*(4*p.a+3*p.b+2*p.c+p.d),p.a+p.b+p.c+p.d+p.e⟩

def check : Nat → Coeff → Bool
  | 0, p => p.signs
  | k+1, p => p.signs || (check k p.half && check k p.flip.half)

def outer (p : Coeff) (l : ℤ) := p.a+l*(p.b+l*(p.c+l*(p.d+l*p.e)))
def inner (p : Coeff) (l r : ℤ) :=
  4*p.a+(3*l+r)*p.b+2*l*(l+r)*p.c+l*l*(l+3*r)*p.d+4*l*l*l*r*p.e

def convert (p : Coeff) (l r : ℤ) : Coeff :=
  ⟨p.outer l, p.inner l r,
    6*p.a+3*(l+r)*p.b+(l*l+4*l*r+r*r)*p.c+
    3*l*r*(l+r)*p.d+6*l*l*r*r*p.e, p.inner r l,p.outer r⟩

def scale (p : Coeff) (z : ℤ) : Coeff := ⟨p.a*z^4,p.b*z^3,p.c*z^2,p.d*z,p.e⟩

def test (p : Coeff) (n : Nat) (l r z : ℤ) := check n ((p.scale z).convert l r)

noncomputable section

def eval (p : Coeff) (t : ℝ) :=
  (p.a:ℝ)*(1-t)^4+p.b*(1-t)^3*t+p.c*(1-t)^2*t^2+p.d*(1-t)*t^3+p.e*t^4

def value (p : Coeff) (x : ℝ) :=
  (p.a:ℝ)+p.b*x+p.c*x^2+p.d*x^3+p.e*x^4

variable {p : Coeff} {n : Nat} {t x : ℝ} {l r z : ℤ}

theorem signs_sound (hp : p.signs = true) (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ p.eval t := by
  simp only [signs,Bool.and_eq_true,decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩
  have hn := sub_nonneg.mpr hu
  unfold eval
  positivity

theorem flip_eq (p : Coeff) (t : ℝ) : p.flip.eval (1-t) = p.eval t := by
  simp only [flip,eval]
  ring

theorem half_eq (p : Coeff) (t : ℝ) : p.half.eval (2*t) = 16*p.eval t := by
  simp only [half,eval]
  push_cast
  ring

theorem check_sound (hp : p.check n = true) (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ p.eval t := by
  induction n generalizing p t with
  | zero => exact signs_sound hp ht hu
  | succ k ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at hp
    rcases hp with h|⟨hl,hr⟩
    · exact signs_sound h ht hu
    rcases le_total t (1/2) with h|h
    · have hq := ih hl (t:=2*t) (by linarith) (by linarith)
      rw [half_eq] at hq
      linarith only [hq]
    · have hq := ih hr (t:=2*(1-t)) (by linarith) (by linarith)
      rw [half_eq,flip_eq] at hq
      linarith only [hq]

theorem convert_eq (p : Coeff) (l r : ℤ) (t : ℝ) :
    (p.convert l r).eval t = p.value (l*(1-t)+(r:ℝ)*t) := by
  simp only [convert,inner,outer,eval,value]
  push_cast
  ring

theorem scale_eq (p : Coeff) (z : ℤ) (x : ℝ) :
    (p.scale z).value (z*x) = (z:ℝ)^4*p.value x := by
  simp only [scale,value]
  push_cast
  ring

/-- All input coefficients and endpoints are integral. The interval in
the original variable is [l/z,r/z]. -/
theorem sound (hp : p.test n l r z = true) (hz : 0 < (z:ℝ)) (hlr : (l:ℝ) < r)
    (hl : (l:ℝ) ≤ z*x) (hr : z*x ≤ (r:ℝ)) : 0 ≤ p.value x := by
  let t := (z*x-l)/((r:ℝ)-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hlr).le
  have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hlr)).mpr (by linarith)
  have hx : (l:ℝ)*(1-t)+r*t = z*x := by
    have hh : t*((r:ℝ)-l) = z*x-l := div_mul_cancel₀ _ (sub_pos.mpr hlr).ne'
    linarith only [hh]
  unfold test at hp
  have h := check_sound hp ht hu
  rw [convert_eq,hx,scale_eq] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hz _)

end

-- Midpoint zero requires a split. The second polynomial is negative
-- between two nonnegative endpoints and must be rejected.
theorem repeated_zero : test ⟨1,-4,4,0,0⟩ 1 0 1 1 = true ∧
    test ⟨1,-4,4,0,0⟩ 0 0 1 1 = false := by decide +kernel

theorem reject_interior : test ⟨1,-5,4,0,0⟩ 5 0 1 1 = false := by decide +kernel

end Coeff
end L128.Quartic
#print axioms L128.Quartic.Coeff.sound
