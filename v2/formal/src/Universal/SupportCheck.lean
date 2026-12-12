import Verify.Quartic
import Universal.SignedPrice

/-! Scale every signed price by 16z, where z is a positive integer.
The long intervals are also scaled by 12. All five interval tests then
use only integer arithmetic. -/
namespace L128.Universal.Price
open Quartic
set_option maxHeartbeats 1300000

structure Raw where
  z : ℤ
  b : ℤ
  s : ℤ
  A : ℤ
  K : ℤ
  k : ℤ
  c : ℤ

namespace Raw
def m (p : Raw) := 2*p.b-p.c
def D (p : Raw) := 4*p.b+p.k-p.K
def Y (p : Raw) := 4*p.b+p.k+p.K-p.s
def EPS (p : Raw) := 3*p.z

def posSmall (p : Raw) : Coeff := ⟨p.m,p.D-p.m,p.A-p.D+4*p.b,-p.A,0⟩
def negSmall (p : Raw) : Coeff := ⟨p.m,p.Y-p.m,p.A-p.Y+4*p.b,-p.A-p.EPS,p.EPS⟩
def posLarge (p : Raw) : Coeff := ⟨12*p.m+p.b,12*p.D+2*p.b,12*p.A+25*p.b,0,0⟩
def negMid (p : Raw) : Coeff := ⟨12*p.m,12*p.Y+p.b,12*p.A+50*p.b,25*p.b-12*p.EPS,0⟩
def negLarge (p : Raw) : Coeff := ⟨12*p.m,12*p.Y+p.b,12*p.A+25*p.b,0,0⟩

def check (p : Raw) (n : Nat) :=
  decide (0 < p.z) && decide (0 ≤ p.k) &&
  p.posSmall.test n 0 1 5 && p.negSmall.test n 0 1 5 &&
  p.posLarge.test n 1 5 5 && p.negMid.test n 20 33 100 && p.negLarge.test n 33 100 100

noncomputable section

def valid (p : Raw) : Prop :=
  let d := (16:ℝ)*p.z
  0 < d ∧ Supports (p.b/d) (p.s/d) (p.A/d) (p.K/d) (p.k/d) (p.c/d)

theorem sound {p : Raw} {n : Nat} (hc : p.check n = true) : p.valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hz,hk⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩
  have hp : (0:ℝ) < p.z := by exact_mod_cast hz
  have hd : (0:ℝ) < 16*p.z := by positivity
  have hd₁ : (0:ℝ) < 12*(16*p.z) := by positivity
  unfold valid
  dsimp only
  refine ⟨hd,div_nonneg (by exact_mod_cast hk) hd.le,?_,?_,?_,?_,?_⟩
  · intro y hl hu
    have h := Quartic.Coeff.sound h0 (x:=y) (by norm_num) (by norm_num)
      (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
    apply nonneg_of_mul_nonneg_right _ hd
    refine h.trans_eq ?_
    simp only [shortPoly,posSmall,D,Y,m,EPS,Quartic.Coeff.value]
    push_cast
    field_simp
  · intro y hl hu
    have h := Quartic.Coeff.sound h1 (x:=y) (by norm_num) (by norm_num)
      (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
    apply nonneg_of_mul_nonneg_right _ hd
    refine h.trans_eq ?_
    simp only [shortPoly,negSmall,D,Y,m,EPS,Quartic.Coeff.value]
    push_cast
    field_simp
    ring
  · intro y hl hu
    have h := Quartic.Coeff.sound h2 (x:=y) (by norm_num) (by norm_num)
      (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
    apply nonneg_of_mul_nonneg_right _ hd₁
    refine h.trans_eq ?_
    simp only [posPoly,posLarge,D,Y,m,EPS,Quartic.Coeff.value]
    push_cast
    field_simp
    ring
  · intro y hl hu
    have h := Quartic.Coeff.sound h3 (x:=y) (by norm_num) (by norm_num)
      (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
    apply nonneg_of_mul_nonneg_right _ hd₁
    refine h.trans_eq ?_
    simp only [midPoly,negMid,D,Y,m,EPS,Quartic.Coeff.value]
    push_cast
    field_simp
    ring
  · intro y hl hu
    have h := Quartic.Coeff.sound h4 (x:=y) (by norm_num) (by norm_num)
      (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
    apply nonneg_of_mul_nonneg_right _ hd₁
    refine h.trans_eq ?_
    simp only [endPoly,negLarge,D,Y,m,EPS,Quartic.Coeff.value]
    push_cast
    field_simp
    ring

theorem all_sound {xs : List Raw} {n : Nat} (h : xs.all (fun a => a.check n) = true) :
    ∀ a ∈ xs, a.valid := fun _ ha => sound (List.all_eq_true.mp h _ ha)

end
end Raw
end L128.Universal.Price
#print axioms L128.Universal.Price.Raw.sound
