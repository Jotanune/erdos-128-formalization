import Fork.Moments

/- The physical side of the two branches. No assumption is made on
the auxiliary field q. The closed branches overlap at d=0. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Universal Universal.Price Curve Curve.Reserve
noncomputable section
set_option maxHeartbeats 1500000

structure Pole where
  d : ℝ
  q : ℝ
  a : ℝ
  p : ℝ
  i : ℝ
  ρ : ℝ
  v : ℝ

namespace Pole

def H (z : Pole) (x y c : ℝ) :=
  (6000*z.p-276)*x^2 + 552*z.d*x*y + 276*(z.d-2*z.a*z.d)*y^2 +
    12000*z.v*z.d*x*c+6000*(z.d-2*z.a*z.d+z.d^2)*z.v*c^2

def L (z : Pole) (x c : ℝ) :=
  (6000*z.p-276-1218*z.d-299*z.d^2)*x^2+
    2*(6000*z.ρ-1770)*z.d*x*c+(6000*z.ρ-1770)*z.d*c^2

structure Heavy (z : Pole) : Prop where
  side : 0 ≤ z.d
  gap : 0 ≤ 6000*z.p-276-552*z.d-322*z.d^2
  mark : ∀ x y c, 0 ≤ z.H x y c

structure Light (z : Pole) : Prop where
  side : z.d ≤ 0
  gap : ∀ x c, 0 ≤ z.L x c

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w I D Z U : V → ℝ}
variable {d a : ℝ}

theorem branch (bcl : Selection.Partitions.{u}) (sc : Scope G w)
    (hi : density G w ≤ 59/200)
    (hz : Mark G w I D Z U d (1-2*a) (1-2*a+d)) (q : ℝ) :
    let z : Pole := ⟨d,q,a,density G D,density G I,density G w,density G U⟩
    Heavy z ∨ Light z := by
  dsimp only
  rcases le_total 0 d with hd|hd
  · left
    refine ⟨hd,?_,?_⟩
    · have h := heavy_bound sc.tf sc.ce hz.split.rest hz.split.other hd hz.ule
      have hb : (21:ℝ)/250 ≤ heavyFee d := le_max_left _ _
      unfold heavyGap at h
      dsimp only
      linarith only [h,mul_le_mul_of_nonneg_left hb (sq_nonneg d),sq_nonneg d]
    · intro x y c
      have hh := sc.retained hz hd (Or.inl rfl) x (-y) (-c) 0
      dsimp only [H]
      linarith only [hh]
  · right
    refine ⟨hd,?_⟩
    have hr : Split w D I (-d) :=
      ⟨hz.split.rest,hz.split.bought,fun x => (add_comm _ _).trans (hz.split.part x),
        by rw [hz.split.other];ring,by rw [hz.split.mass];ring⟩
    have hu : -d ≤ 1 := by
      have hh := Finset.sum_nonneg (s:=Finset.univ) fun i _ => (hr.bought i).1
      rw [hr.mass] at hh
      linarith only [hh]
    have h := light_bound (Curve.selected bcl sc.tf) sc.tf sc.ce hr (neg_nonneg.mpr hd) hu
    have hb : (59:ℝ)/1000 ≤ lightFee (-d) := le_max_left _ _
    unfold lightGap at h
    have he : 0 ≤ 6000*density G D-276-1218*d-299*d^2-(6000*density G w-1770)*d := by
      linarith only [h,mul_le_mul_of_nonneg_left hb (sq_nonneg (-d)),sq_nonneg d]
    have hf : 0 ≤ (6000*density G w-1770)*d :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith only [hi]) hd
    intro x c
    dsimp only [L]
    linarith only [mul_nonneg he (sq_nonneg x),mul_nonneg hf (sq_nonneg (x+c))]

end Pole
end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Pole.branch
