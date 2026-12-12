import PetersenCurve.Incidence

/- A balanced blow-up of Petersen is meant on positive support. The
   labels of the zero-capacity vertices are immaterial. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i z u : V}

def push (f : V → ℝ) (π : V → Name) (a : Name) := ∑ i, if π i=a then f i else 0
def IsPetersen (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∃ π : V → Name, (∀ a,push w π a=1/10) ∧
    ∀ i j,0<w i → 0<w j → (G.Adj i j ↔ petersen.Adj (π i) (π j))

def Frame.quotient (M : Frame G X Y) (i : V) : Name :=
  if 0<X i then .inl (M.code i) else .inr (M.site i)

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem on_left (M : Frame G X Y) (hi : 0<X i) : M.quotient i=.inl (M.code i) ∧
    X i=w i ∧ Y i=0 := by
  have he := (p.sep i).resolve_left hi.ne'
  exact ⟨if_pos hi,by simpa only [he,add_zero] using p.d.join i,he⟩

theorem on_right (M : Frame G X Y) (hi : 0<Y i) : M.quotient i=.inr (M.site i) ∧
    Y i=w i ∧ X i=0 := by
  have he := (p.sep i).resolve_right hi.ne'
  exact ⟨if_neg (not_lt.mpr he.le),by simpa only [he,zero_add] using p.d.join i,he⟩

theorem side (hi : 0<w i) : 0<X i ∨ 0<Y i := by
  rw [←p.d.join i] at hi
  by_contra! h
  linarith only [hi,h.1,h.2]

theorem names (M : Frame G X Y) (hc : M.clean) (a : Name) :
    push w M.quotient a=1/10 := by
  rcases a with x|s
  · refine Eq.trans ?_ (p.words M hc x)
    apply sum_congr rfl
    intro i _
    rcases (p.hw.1 i).eq_or_lt with h|h
    · have h₀ : X i=0 := by linarith only [h,p.d.join i,p.d.left i,p.d.right i]
      simp [←h,h₀]
    rcases p.side h with hx|hy
    · obtain ⟨ha,hb,-⟩ := p.on_left M hx
      simp [ha,hb]
    · obtain ⟨ha,-,hb⟩ := p.on_right M hy
      simp [ha,hb]
  · refine Eq.trans ?_ (p.places M s)
    apply sum_congr rfl
    intro i _
    rcases (p.hw.1 i).eq_or_lt with h|h
    · have h₀ : Y i=0 := by linarith only [h,p.d.join i,p.d.left i,p.d.right i]
      simp [←h,h₀]
    rcases p.side h with hx|hy
    · obtain ⟨ha,-,hb⟩ := p.on_left M hx
      simp [ha,hb]
    · obtain ⟨ha,hb,-⟩ := p.on_right M hy
      simp [ha,hb]

theorem isPetersen : IsPetersen G w := by
  obtain ⟨M,hc⟩ := p.oriented
  refine ⟨M.quotient,p.names M hc,?_⟩
  intro i j hi hj
  rcases p.side hi with a|a <;> rcases p.side hj with b|b
  · rw [(p.on_left M a).1,(p.on_left M b).1]
    exact iff_false_intro (no_link p.d.left p.small a b)
  · rw [(p.on_left M a).1,(p.on_right M b).1]
    exact p.small_large M hc a b
  · rw [(p.on_right M a).1,(p.on_left M b).1,G.adj_comm,petersen.adj_comm]
    exact p.small_large M hc b a
  · rw [(p.on_right M a).1,(p.on_right M b).1]
    exact p.large_large M a b

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.isPetersen

