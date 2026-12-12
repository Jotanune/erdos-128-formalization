import Density.Plane

/-! Four free positions. The two independent readings of the localiser and the two reads supplying its tariff can coincide as vertices. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}
open L128.Tariff
variable {r : Rate}

def lift2 (M : Mark V Ω) (q p : ℕ → ℝ) (z : Twin V Ω) : ℝ :=
  q (M.tag z.1)*p (M.tag z.2)

def testRow (r : Rate) (t e x y u v q p a b : ℝ) : ℝ :=
  atom r e x y*(q*a+p*b)+slope r e x y u v*(q*b+p*a)
    +major r e u v*(4*(t^2*(q*a)+(1-t)^2*(p*b)))

theorem local_square (h : Stage G w A p B) (hr : Valid.{u} r) (M : Mark V Ω)
    {X Y : ℕ → ℝ} (hx : ∀ i, |X i|+|Y i| ≤ 1) (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1) :
    0 ≤ lawMean (twice w p)
      (fun z=>atom r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2))) +
    t * lawMean (twice w p)
      (fun z=>slope r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2))
                                     (Y (M.tag z.1)) (Y (M.tag z.2))) +
    t^2 * lawMean (twice w p)
      (fun z=>curve r (one (edge B M z)) (Y (M.tag z.1)) (Y (M.tag z.2))) := by
  have H := atom_valid h hr M (X:=fun i=>X i+t*Y i) (fun i=>admissible (hx i) lo hi)
  simpa only [atom_step,lawMean_add,lawMean_smul] using H

theorem adaptive (h : Stage G w A p B) (hr : Valid.{u} r) (M : Mark V Ω)
    {X Y : ℕ → ℝ} (hx : ∀ i, |X i|+|Y i| ≤ 1) (q P : ℕ → ℝ) (t : ℝ) :
    0 ≤ lawMean (productLaw (twice w p) (twice w p)) (fun z=>
      testRow r t (one (edge B M z.1)) (X (M.tag z.1.1)) (X (M.tag z.1.2))
        (Y (M.tag z.1.1)) (Y (M.tag z.1.2))
        (q (M.tag z.2.1)) (P (M.tag z.2.1)) (q (M.tag z.2.2)) (P (M.tag z.2.2))) := by
  let c (z : Twin V Ω) := atom r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2))
  let a (z : Twin V Ω) := slope r (one (edge B M z)) (X (M.tag z.1)) (X (M.tag z.2))
      (Y (M.tag z.1)) (Y (M.tag z.2))
  let b (z : Twin V Ω) := major r (one (edge B M z)) (Y (M.tag z.1)) (Y (M.tag z.2))
  apply localize (twice w p) c a b (lift2 M q q) (lift2 M P P)
    (fun z=>lift2 M q P z+lift2 M P q z) t
  unfold lift2
  simp only [lawMean_add,no_edge]
  exact envelope (major_bounds h r M Y) (local_square h hr M hx)
    (mass (tilt w p M q)) (mass (tilt w p M P)) t

end
end L128.Density
#print axioms L128.Density.adaptive
