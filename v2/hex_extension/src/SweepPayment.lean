import SweepEdges
open Finset
namespace SparseHalfSuite.Graphon.Third.Sweep
noncomputable section
set_option maxHeartbeats 1500000
variable {R : Type} [LinearOrder R] [Fintype R]

variable {A B C u v:R→ℝ} {e:ℝ}

theorem first_bill (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (p : Prefix u) (q : Prefix v)
    (thin : Narrow A B) (half : amount (tail A u)+amount (head B v)=1/2)
    (cheap : score A B u + loss A B u ≤ score A B v + loss A B v + e) :
    tri (tail A u) (head B v) ≤ 1/50+e:=by
  have hit:=one_turn A B u q
  dsimp only at hit
  rw [half] at hit
  have disjoint:=do_not_meet a b p q thin half
  have pos:=tri_nonneg (tail_pos q b) (head_pos p a)
  unfold score at cheap
  nlinarith only [cheap,pos,hit,disjoint,sq_nonneg (amount (head A v)-amount (head A u)-1/5)]

theorem second_bill (a : ∀ i,0≤A i) (b : ∀ i,0≤B i) (c : ∀ i,0≤C i)
    (p : Prefix u) (q : Prefix v)
    (half : amount (tail A u)+amount B+amount (head C v)=1/2)
    (cheap : score A B u+loss A B u ≤ score A B 1+score B C v+loss B C v+e) :
    tri (tail A u) B+tri B (head C v)+tri (head C v) (tail A u) ≤ 1/50+e:=by
  have hit:=two_turns A B C u q
  dsimp only at hit
  rw [half] at hit
  have rest:=tri_upper (head_pos q c) (tail_pos p a)
  unfold score at cheap
  rw [head_full] at cheap
  nlinarith only [hit,rest,cheap,fee_le a b u,fee_cap b c q,mass_tail A u,
     sq_nonneg (amount (tail A u)+amount (head B v)-1/5)]

end
end SparseHalfSuite.Graphon.Third.Sweep
#print axioms SparseHalfSuite.Graphon.Third.Sweep.first_bill
#print axioms SparseHalfSuite.Graphon.Third.Sweep.second_bill
