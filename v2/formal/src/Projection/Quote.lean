import Projection.Parcel

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Hinge
namespace OptionField

def plus (f : OptionField) (a : Slot) :=
  (f.Z+f.K-light)*a.X+S*(a.L-a.J)

def amount (f : OptionField) (e : Bool) (a b : Slot) : ℤ :=
  4*f.Z*(S*(if e then a.P*b.P else 0)-half*a.U*b.U-f.K*a.X*b.X)
    -2*f.Z*S*(a.L*b.X+b.L*a.X)+f.plus a*f.plus b

def sR (f : OptionField) := (f.z:ℝ)/10000
def kR (f : OptionField) := slope ((f.η:ℝ)/10000)

theorem amount_eq (f : OptionField) (e : Bool) (a b : Slot) :
    (f.amount e a b:ℝ)= (S:ℝ)^2*pair f.sR f.kR e a.real b.real := by
  cases e <;>
    simp only [amount,plus,S,K,Z,half,light,pair,entry,Slot.real,sR,kR,slope,
               Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

def ticket (f : OptionField) (e : Bool) (a b x y : Slot) : Blend :=
  ⟨2*f.amount e a x,f.amount e a y+f.amount e b x,2*f.amount e b y⟩

theorem ticket_eq (f : OptionField) (e : Bool) (a b x y : Slot) (t : ℝ) :
    (f.ticket e a b x y).eval t =
      2*(S:ℝ)^2*pair f.sR f.kR e (mix t a.real b.real) (mix t x.real y.real) := by
  simp only [ticket,Blend.eval,Int.cast_mul,Int.cast_add,Int.cast_ofNat,amount_eq,
    mix_left, mix_right]
  ring

def route (f : OptionField) (a b : ℕ) (e : Bool) :=
  f.ticket e (f.lo.slot f a) (f.hi.slot f a) (f.lo.slot f b) (f.hi.slot f b)
def rP (f : OptionField) (t : ℝ) (a : ℕ) :=
  (1-t)*(f.lo.slot f a).P+t*(f.hi.slot f a).P
def rL (f : OptionField) (t : ℝ) (a : ℕ) :=
  tangent ((f.η:ℝ)/10000) ((f.r:ℝ)/10000) (f.U t)
    (if a.testBit f.root then f.rP t a else 0)

theorem rP_le (f : OptionField) {t : ℝ} (ht : 0≤t) (ht' : t≤1) (a : ℕ) :
    0≤f.rP t a ∧ f.rP t a≤f.U t :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (f.lo.admissible f a).1)
               (mul_nonneg ht (f.hi.admissible f a).1),
   add_le_add (mul_le_mul_of_nonneg_left (f.lo.admissible f a).2 (sub_nonneg.mpr ht'))
              (mul_le_mul_of_nonneg_left (f.hi.admissible f a).2 ht)⟩

theorem route_entry (f : OptionField) (t : ℝ) (a : ℕ) :
    mix t (f.lo.slot f a).real (f.hi.slot f a).real=
      ⟨f.U t,f.rP t a,2*f.rP t a-f.U t,f.rL t a,f.J t⟩ := by
  simp only [mix,Slot.real,Arm.marked,Slot.X,Int.cast_sub,Int.cast_mul,
       Int.cast_ofNat,rL,rP,U,J,Parcel.mk.injEq]
  refine ⟨rfl,True.intro,?_,?_,rfl⟩
  · have eq (b : Arm) : (b.slot f a).U=b.height := rfl
    simp only [eq]
    ring
  · cases h:a.testBit f.root <;> simp only [tangent,h,Bool.false_eq_true,↓reduceIte] <;> ring
end OptionField
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.amount_eq
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.ticket_eq
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.rP_le
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.route_entry
