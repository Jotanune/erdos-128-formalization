import SweepLoss
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

variable {A B C u v:R→ℝ}

/-- The endpoint can lie in the following colour, or two colours on. -/
theorem one_turn (A B u : R→ℝ) (q : Prefix v) :
    let m:=amount (head A v)-amount (head A u)
    tri (tail A u) (head B v)=
      m*(amount (tail A u)+amount (head B v))-m^2/2-front A B v+front A B u+
        loss A B u+loss A B v-tri (tail B v) (head A u):=by
  dsimp only
  have t:=diagonal_rev A B q
  rw [tri_tail] at t
  have r:=tri_skew (head A v) (head B v)
  have s:=tri_skew (head A u) (head B v)
  rw [tri_tail A,tri_tail B,mass_tail]
  unfold front
  rw [show loss A B u=tri B (head A u)-tri (head B u) (head A u) from tri_tail _ _ _]
  linarith only [t,r,s]

theorem two_turns (A B C u : R→ℝ) (q : Prefix v) :
    let m:=amount (tail A u)+amount (head B v)
    tri (tail A u) B+tri B (head C v)+amount (head C v)*amount (tail A u)=
      m*(amount (tail A u)+amount B+amount (head C v))-m^2/2-
        (front A B 1-front A B u+front B C v)+loss A B u+loss B C v:=by
  dsimp only
  have t:=diagonal_rev B C q
  rw [tri_tail] at t
  have r:=tri_skew (head B v) (head C v)
  have s:=tri_skew A B
  have p:=tri_skew (head A u) B
  unfold front
  rw [head_full,head_full,tri_tail,mass_tail]
  rw [show loss A B u=tri B (head A u)-tri (head B u) (head A u) from tri_tail _ _ _]
  linarith only [t,r,s,p]

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.one_turn
#print axioms SparseHalfSuite.Graphon.Third.Sweep.two_turns
