import PetersenCurve.Tight

/- A two-root signing. Cross-correlation is unnormalised. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i u z b : V} {T : ℝ} {F : V → ℝ}

def bit (G : SimpleGraph V) (b u : V) : ℝ := if G.Adj b u then 1 else -1
def column (G : SimpleGraph V) (X : V → ℝ) (u b : V) := X b*bit G b u
def dot (G : SimpleGraph V) (X : V → ℝ) (u z : V) :=
  ∑ b,X b*(bit G b u*bit G b z)
def turn (G : SimpleGraph V) (X : V → ℝ) (i u b : V) := -bit G i u*column G X u b

omit [Fintype V] in
theorem bit_rev (G : SimpleGraph V) (u z : V) : bit G u z=bit G z u := by
  by_cases h : G.Adj u z
  · simp [bit,h,G.symm h]
  · simp [bit,h,show ¬ G.Adj z u from fun e => h (G.symm e)]

omit [Fintype V] in
theorem sign (G : SimpleGraph V) (b u : V) : bit G b u=1 ∨ bit G b u= -1 := by
  unfold bit
  split_ifs <;> simp

omit [Fintype V] in
theorem sign_sq (G : SimpleGraph V) (b u : V) : bit G b u*bit G b u=1 := by
  rcases sign G b u with e|e <;> rw [e] <;> norm_num

theorem col_sum (G : SimpleGraph V) (X : V → ℝ) (u : V) :
    ∑ b,column G X u b=2*weightedDegree G X u-∑ b,X b := by
  unfold weightedDegree
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  rw [column,bit_rev,bit]
  split_ifs <;> ring

theorem col_deg (G : SimpleGraph V) (X : V → ℝ) (u z : V) :
    2*weightedDegree G (column G X u) z =
      (∑ b,column G X u b)+dot G X u z := by
  unfold dot weightedDegree
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [bit_rev G b z]
  simp only [column,bit]
  split_ifs <;> ring

/-- Used with two complementary halves. The sum of their costs is
(E(w)+E(F))/2 with F a zero-mean signed perturbation. -/
theorem signed_floor (hw : Normalized w) (H : NoCheapHalf G w T)
    (h : ∀ v, -w v≤F v ∧ F v≤w v) (m : ∑ v,F v=0) :
    4*T≤energy G w+energy G F := by
  have P (c : ℝ) (hc : c=1 ∨ c= -1) :
      T ≤ (1/2)^2*(energy G w+c*interaction G w F+c^2*energy G F) := by
    rw [←energy_affine,←energy_scale]
    apply H
    constructor
    · intro v
      rcases hc with rfl|rfl <;> constructor <;> linarith only [(h v).1,(h v).2]
    rw [←mul_sum,sum_add_distrib,←mul_sum,hw.2,m]
    norm_num
  linarith only [P 1 (.inl rfl),P (-1) (.inr rfl)]

namespace Tight
theorem center_x (p : Tight G w X Y r) (hu : 0<Y u) : ∑ b,column G X u b=0 := by
  rw [col_sum,(p.y_deg hu).1,p.d.first]
  ring

theorem center_y (p : Tight G w X Y r) (hi : 0<X i) : ∑ z,column G Y i z=0 := by
  rw [col_sum,p.x_deg hi,p.d.second]
  ring

theorem opposite (p : Tight G w X Y r) (hi : 0<X i) (hu : 0<Y u) (hz : 0<Y z)
    (e : G.Adj u z) : bit G i u= -bit G i z := by
  by_cases a : G.Adj i u
  · have c := p.tf i u z a e
    simpa [bit,a,show ¬ G.Adj i z from fun l=>c (G.symm l)]
  by_cases h : G.Adj i z
  · simp [bit,a,h]
  obtain ⟨s,ez⟩ := p.split hi
  have x : 0<outside G Y i u := by simpa [outside,side,restricted,neighborSites,a]
  have y : 0<outside G Y i z := by simpa [outside,side,restricted,neighborSites,h]
  exact (no_link s.right ez x y e).elim

theorem energy_y (p : Tight G w X Y r) (hi : 0<X i) :
    energy G (column G Y i) = -energy G Y := by
  unfold energy
  rw [←neg_div,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : G.Adj u z
  · rw [if_pos h,if_pos h,column,column,bit_rev G u i,bit_rev G z i]
    rcases (p.d.right u).eq_or_lt with q|q
    · rw [←q];ring
    rcases (p.d.right z).eq_or_lt with t|t
    · rw [←t];ring
    rw [p.opposite hi q t h]
    rcases sign G i z with l|l <;> rw [l] <;> ring
  simp [h]

theorem energy_x (p : Tight G w X Y r) (i u : V) :
    energy G (turn G X i u)=0 := by
  unfold energy
  suffices hh : ∀ b z, (if G.Adj b z then turn G X i u b * turn G X i u z else 0)=0 by
    simp [hh]
  intro b z
  rcases (p.d.left b).eq_or_lt with h|h
  · simp [turn,column,←h]
  rcases (p.d.left z).eq_or_lt with t|t
  · simp [turn,column,←t]
  exact if_neg (no_link p.d.left p.small h t)

theorem signed_price (p : Tight G w X Y r) (hi : 0<X i) (hu : 0<Y u) :
    4*height r ≤ r*(1-r)/2 + interaction G (turn G X i u) (column G Y i) := by
  have P : 4*height r ≤ energy G w+
      energy G (fun v => turn G X i u v+column G Y i v) := by
    apply signed_floor p.hw p.H
    · intro v
      rw [←p.d.join v]
      unfold turn column
      rcases sign G i u with a|a <;> rcases sign G v u with d|d <;>
        rcases sign G v i with f|f <;> rw [a,d,f] <;>
        constructor <;> linarith only [p.d.left v,p.d.right v]
    rw [sum_add_distrib,p.center_y hi]
    unfold turn
    rw [←mul_sum,p.center_x hu,mul_zero,add_zero]
  have K := energy_affine G X Y 1
  simp only [one_mul,one_pow,p.d.join,p.small,p.fee] at K
  have F := energy_affine G (turn G X i u) (column G Y i) 1
  simp only [one_mul,one_pow,p.energy_x,p.energy_y hi] at F
  rw [F,K] at P
  linarith only [P]
end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.signed_floor
#print axioms L128.PetersenCurve.Tight.signed_price

