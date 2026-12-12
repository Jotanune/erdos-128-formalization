import PetersenCurve.Pole

/- Orthogonal triples of columns at the endpoint. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z : V} {M₁ M₂ M₃ : Pole G Y}

structure Frame (G : SimpleGraph V) (X Y : V → ℝ) where
  a : Pole G Y
  b : Pole G Y
  c : Pole G Y
  ab : dot G X a.a b.a=0
  ac : dot G X a.a c.a=0
  bc : dot G X b.a c.a=0

omit [Fintype V] in
theorem Pole.empty (A : Pole G Y) (h : ¬A.contains z) : A.mass z=0 := by
  simp [Pole.mass,pair,hit,(not_or.mp h).1,(not_or.mp h).2]

omit [Fintype V] in
theorem Pole.nonneg (A : Pole G Y) (z : V) : 0≤A.mass z := by
  unfold Pole.mass pair hit
  split_ifs <;> norm_num

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem another (A B : Pole G Y) : ∃ C : Pole G Y,dot G X A.a C.a=0 ∧ dot G X B.a C.a=0 := by
  have hh : 0<∑ z,Y z*(1-A.mass z-B.mass z) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,p.d.second,p.mass_of]
    norm_num
  obtain ⟨z,hz⟩ := mass_pos hh
  have hy : 0<Y z := lt_of_le_of_ne (p.d.right z)
    (fun e => by rw [←e,zero_mul] at hz; exact lt_irrefl _ hz)
  have he := pos_of_mul_pos_right hz hy.le
  obtain ⟨C,rfl⟩ := p.poles hy
  exact ⟨C,p.outside A hy (fun e => by linarith only [he,p.occupied A e,B.nonneg C.a]),
    p.outside B hy (fun e => by linarith only [he,p.occupied B e,A.nonneg C.a])⟩

theorem frame : Nonempty (Frame G X Y) := by
  obtain ⟨u,hu⟩ := mass_pos (U:=Y) (by rw [p.d.second];norm_num)
  obtain ⟨A,-⟩ := p.poles hu
  obtain ⟨B,h₁,-⟩ := p.another A A
  obtain ⟨C,h₂,h₃⟩ := p.another A B
  exact ⟨⟨A,B,C,h₁,h₂,h₃⟩⟩

theorem swap_orthogonal {A B : Pole G Y} (h : dot G X A.a B.a=0) :
    dot G X A.b B.b=0 := by
  rw [dot_swap (p.flip A).symm _ p.d.left,dot_rev,dot_swap (p.flip B).symm _ p.d.left,dot_rev,h]
  norm_num

def swap (M : Frame G X Y) : Frame G X Y :=
  ⟨M.a.swap,M.b.swap,M.c.swap,p.swap_orthogonal M.ab,p.swap_orthogonal M.ac,p.swap_orthogonal M.bc⟩

theorem covering (M : Frame G X Y) (hz : 0<Y z) :
    M.a.contains z ∨ M.b.contains z ∨ M.c.contains z := by
  have h (u : V) (hu : 0<Y u) : 0≤1-M.a.mass u-M.b.mass u-M.c.mass u := by
    by_cases ha : M.a.contains u
    · have nb := p.disjoint M.a M.b M.ab hu ha
      have nc := p.disjoint M.a M.c M.ac hu ha
      rw [p.occupied M.a ha,M.b.empty nb,M.c.empty nc]
      norm_num
    rw [M.a.empty ha]
    by_cases hb : M.b.contains u
    · rw [p.occupied M.b hb,M.c.empty (p.disjoint M.b M.c M.bc hu hb)]
      norm_num
    rw [M.b.empty hb]
    by_cases hc : M.c.contains u
    · rw [p.occupied M.c hc];norm_num
    rw [M.c.empty hc];norm_num
  have he := zero_on_supp p.d.right h (by
    simp only [mul_sub,mul_one,sum_sub_distrib,p.d.second,p.mass_of]
    norm_num) hz
  by_contra! h
  rw [M.a.empty h.1,M.b.empty h.2.1,M.c.empty h.2.2] at he
  norm_num at he

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.frame
#print axioms L128.PetersenCurve.Tight.covering

