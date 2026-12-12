import Projection.Decisions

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

structure Parcel where
  U : ℝ
  p : ℝ
  X : ℝ
  L : ℝ
  J : ℝ

def Slot.real (a : Slot) : Parcel :=
  ⟨a.U,a.P,a.X,a.L,a.J⟩
def mix (t : ℝ) (a b : Parcel) : Parcel :=
  ⟨(1-t)*a.U+t*b.U,(1-t)*a.p+t*b.p,(1-t)*a.X+t*b.X,(1-t)*a.L+t*b.L,(1-t)*a.J+t*b.J⟩
def pair (z k : ℝ) (e : Bool) (a b : Parcel) :=
  entry z k (2*(23/1000)) (59/1000) e a.U a.p a.X a.L a.J b.U b.p b.X b.L b.J

theorem mix_left (t z k : ℝ) (e : Bool) (a b c : Parcel) :
    pair z k e (mix t a b) c=(1-t)*pair z k e a c+t*pair z k e b c := by
  cases e <;> simp only [pair,mix,entry,Bool.false_eq_true,↓reduceIte] <;> ring

theorem mix_right (t z k : ℝ) (e : Bool) (a b c : Parcel) :
    pair z k e c (mix t a b)=(1-t)*pair z k e c a+t*pair z k e c b := by
  cases e <;> simp only [pair,mix,entry,Bool.false_eq_true,↓reduceIte] <;> ring

end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.mix_left
#print axioms L128.Bound23.Price.Projection.Hinge.mix_right
