import PetersenCurve.Parity
import PetersenCurve.Word

/- The small side consists exactly of the four parity words. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

def Frame.axis (M : Frame G X Y) (k : Fin 3) : Pole G Y :=
  if k.val=0 then M.a else if k.val=1 then M.b else M.c
def Frame.code (M : Frame G X Y) (i : V) : Fin 4 :=
  if M.dn i=3 then 0 else if G.Adj M.a.a i then 1 else if G.Adj M.b.a i then 2 else 3

theorem Frame.orthogonal (M : Frame G X Y) (j k : Fin 3) (hne : j≠k) :
    dot G X (M.axis j).a (M.axis k).a=0 := by
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    first | contradiction | exact M.ab | exact M.ac | exact M.bc |
      rw [dot_rev];first | exact M.ab | exact M.ac | exact M.bc

theorem word_data (u : Fin 4) :
    ((if Examples.bit u 0 then (1:ℝ) else 0)*(if Examples.bit u 1 then 1 else 0) =
      if u=0 then 1 else 0) ∧
    ∀ k : Fin 3, (if Examples.bit u k then (1:ℝ) else 0) =
      (if u=0 then 1 else 0) + (if u=k.succ then 1 else 0) := by
  constructor
  · rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num [Examples.bit,Fin.ext_iff]
  intro k
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> norm_num [Examples.bit,Fin.ext_iff]

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem decoded (M : Frame G X Y) (hc : M.clean) (hi : 0<X i) (k : Fin 3) :
    G.Adj (M.axis k).a i ↔ Examples.bit (M.code i) k := by
  have hh := p.parity M hc hi
  unfold Frame.code
  by_cases a : G.Adj M.a.a i <;> by_cases b : G.Adj M.b.a i <;> by_cases c : G.Adj M.c.a i <;>
    norm_num [Frame.dn,hit,a,b,c] at hh ⊢
  all_goals rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    norm_num [Examples.bit,Frame.axis,a,b,c]

theorem number (M : Frame G X Y) (hc : M.clean) (hi : 0<X i) (k : Fin 3) :
    hit G (M.axis k).a i=(if Examples.bit (M.code i) k then 1 else 0) := by
  simp only [hit,p.decoded M hc hi]

theorem full_word (M : Frame G X Y) (hc : M.clean) :
    ∑ i,(if M.code i=0 then X i else 0)=1/10 := by
  refine Eq.trans ?_ (p.x_pair M.a M.b M.ab)
  apply sum_congr rfl
  intro i _
  rcases (p.d.left i).eq_or_lt with he|hi
  · simp [←he]
  change _=X i*(hit G (M.axis 0).a i*hit G (M.axis 1).a i)
  rw [p.number M hc hi 0,p.number M hc hi 1,(word_data _).1]
  split_ifs <;> ring

theorem words (M : Frame G X Y) (hc : M.clean) (x : Fin 4) :
    ∑ i,(if M.code i=x then X i else 0)=1/10 := by
  cases x using Fin.cases with
  | zero => exact p.full_word M hc
  | succ k =>
    have H : (∑ i,X i*hit G (M.axis k).a i)=
        (∑ i,if M.code i=0 then X i else 0)+(∑ i,if M.code i=k.succ then X i else 0) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rcases (p.d.left i).eq_or_lt with he|hi
      · simp [←he]
      rw [p.number M hc hi k,(word_data _).2]
      split_ifs <;> ring
    rw [p.x_class _ (M.axis k).pos,p.full_word M hc] at H
    linarith only [H]

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.words

