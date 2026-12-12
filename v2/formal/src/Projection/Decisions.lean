import Projection.HingeMean
import Projection.Coupon

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


namespace Hinge

/-- At one endpoint, the offer has total capacity U. The signed field
is clipped by construction, also on signatures never visited by the graph. -/
structure Arm where
  tick : ℕ
  J : ℤ
  bias : Array ℕ

structure OptionField where
  lo : Arm
  hi : Arm
  η : ℕ
  r : ℤ
  root : ℕ
  price : ℕ
  den : ℕ
  z : ℕ

def unit : ℤ := 500000000000000
def S : ℤ := 2500000
def light : ℤ := 147500
def half : ℤ := 115000

structure Slot where
  U : ℤ
  P : ℤ
  L : ℤ
  J : ℤ
def Slot.X (p : Slot) := 2*p.P-p.U

namespace Arm
def height (b : Arm) : ℤ := unit*10000*b.tick
def quantity (b : Arm) (x : ℕ) : ℤ := (min 10000 (b.bias[x]?.getD 5000):ℕ)* (b.tick:ℤ)
def slot (b : Arm) (f : OptionField) (x : ℕ) : Slot :=
  let v : ℤ:=10000*b.tick
  let p:=b.quantity x
  let a:=if x.testBit f.root then p else 0
  let e : ℤ:=f.η
  let L:=23*(2*(10000-e)*100000000*v+
        e*(2*f.r*10000*v-f.r^2*(v-2*a)))
  ⟨b.height,unit*p,L,b.J⟩

theorem admissible (b : Arm) (f : OptionField) (x : ℕ) :
    (0:ℝ)≤(b.slot f x).P ∧ ((b.slot f x).P:ℝ)≤b.height := by
  have he:=(Nat.cast_le (α:=ℤ)).mpr (min_le_left 10000 (b.bias[x]?.getD 5000))
  have hk:=mul_le_mul_of_nonneg_right he (Int.natCast_nonneg b.tick)
  have hc : unit*b.quantity x ≤ b.height := by
    unfold quantity height
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hk) (by decide)
  have hn : 0≤unit*b.quantity x := by unfold unit quantity; positivity
  exact ⟨by dsimp only [slot];exact_mod_cast hn,by dsimp only [slot];exact_mod_cast hc⟩

theorem marked (b : Arm) (f : OptionField) (x : ℕ) :
    ((b.slot f x).L:ℝ)=tangent ((f.η:ℝ)/10000) ((f.r:ℝ)/10000)
      b.height (if x.testBit f.root then (b.slot f x).P else 0) := by
  cases h:x.testBit f.root <;>
    simp only [slot,h,Bool.false_eq_true,↓reduceIte,height,unit,tangent] <;> push_cast <;> ring
end Arm

namespace OptionField
def K (f : OptionField) : ℤ := 21*(10000-(f.η:ℤ))
def Z (f : OptionField) : ℤ := 250*f.z
def gap (f : OptionField) (I : Band) : Blend :=
  let u:=f.lo.height; let v:=f.hi.height
  let l:=I.lo-92000; let h:=I.hi-92000
  ⟨2*(1000000*f.lo.J-l*u),
    1000000*(f.lo.J+f.hi.J)-l*v-h*u,
    2*(1000000*f.hi.J-h*v)⟩

def good (f : OptionField) (r : ℕ) (I : Band) :=
  decide (0<f.lo.tick ∧ 0<f.hi.tick ∧ f.η≤10000 ∧ f.root<r ∧ 0<f.den ∧ 0<f.z)
  && (f.gap I).test

def U (f : OptionField) (t : ℝ) := (1-t)*f.lo.height+t*f.hi.height
def J (f : OptionField) (t : ℝ) := (1-t)*f.lo.J+t*f.hi.J

variable {f : OptionField} {r : ℕ} {I : Band} {t ρ : ℝ}
theorem sum_pos (h : f.good r I=true) (ht : 0≤t) (ht' : t≤1) : 0<f.U t := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu,_⟩,_⟩:=h
  have hx : (0:ℝ)<f.lo.height := by unfold Arm.height unit;positivity
  have hy : (0:ℝ)<f.hi.height := by unfold Arm.height unit;positivity
  rcases eq_or_lt_of_le ht' with e|e
  · rw [U,e];simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) hx) (mul_nonneg ht hy.le)

theorem density_bound (h : f.good r I=true) (ht : 0≤t) (ht' : t≤1)
    (he : 1000000*ρ=(1-t)*I.lo+t*I.hi) :
    f.U t*(ρ-4*(23/1000))≤f.J t := by
  simp only [good,Bool.and_eq_true] at h
  have hn:=Blend.positive h.2 ht ht'
  have e:=congrArg (fun x:ℝ=>x*f.U t) he
  unfold U at *
  unfold J
  simp only [gap,Blend.eval] at hn
  push_cast at hn
  dsimp only at e
  linarith only [hn,e]
end OptionField
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.Arm.admissible
#print axioms L128.Bound23.Price.Projection.Hinge.Arm.marked
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.sum_pos
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.density_bound
