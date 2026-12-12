import Fork.Shield

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

def opposite (p : Blend) := Blend.sub 16 (.fixed 1) p
def shift (p : Blend) := Blend.sub 16 (.mul 16 2 1 p) (.fixed 1)
def side (up : Bool) : ℤ := if up then 1 else -1
def focus (up : Bool) (p : Blend) := if up then p else opposite p
def orient (p : Blend) (flip : Bool) := if flip then opposite p else p

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p v : Blend}

structure Directed {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V)
    (s : Stamp) (small up : Bool) (p : Blend) : Prop where
  on : Scene G w r s (capValue small)
  sel : Chosen w (load G w r p) (tot G w r (shift p))
  dir : 0 ≤ (side up:ℝ)*tot G w r (shift p)

theorem shift_mean (hw : Normalized w) (G : SimpleGraph V) (r : ℕ → V) (p : Blend) :
    tot G w r (shift p)=2*tot G w r p-1 := by
  rw [shift,tot_sub,tot_mul _ _ _ _ (by decide : 0<1),tot_one hw]
  norm_num

theorem Directed.start (h : Scene G w r s (capValue small)) (hp : bounded s p=true)
    (hd : 0 ≤ (side up:ℝ)*tot G w r (shift p)) : Directed G w r s small up p := by
  refine ⟨h,⟨h.sub hp,?_⟩,hd⟩
  rw [shift_mean h.sc.hw,tot]
  ring

variable (h : Directed G w r s small up p)
include h

theorem Directed.rev (flip : Bool) :
    Directed G w r s small (up != flip) (orient p flip) := by
  cases flip
  · simpa [orient] using h
  have hp : Subweight w (load G w r (opposite p)) := by
    rw [opposite,load_sub,load_one]
    exact fun i => ⟨sub_nonneg.mpr (h.sel.bought i).2,sub_le_self _ (h.sel.bought i).1⟩
  refine ⟨h.on,⟨hp,?_⟩,?_⟩
  · rw [shift_mean h.on.sc.hw,tot]
    ring
  · have hh := h.dir
    rw [shift_mean h.on.sc.hw] at hh
    simp only [orient,if_true,shift_mean h.on.sc.hw,opposite,tot_sub,tot_one h.on.sc.hw]
    cases up <;> norm_num [side] at hh ⊢ <;> linarith only [hh]

theorem Directed.stock {u : Shield} (hc : u.valid s small (focus up p) v=true)
    (hn : bounded s v=true) (hu : below s v (focus up p)=true) :
    Stock w (load G w r p) (load G w r v) (tot G w r (shift p))
      (side up) (2*tot G w r v) := by
  refine ⟨by cases up <;> norm_num [side],h.dir,fun i => (h.on.sub hn i).1,?_,?_,rfl,?_⟩
  · intro he
    have hh := h.on.order hu
    cases up
    · norm_num [side] at he
    · exact hh
  · intro he
    have hh := h.on.order hu
    cases up
    · simpa only [focus,Bool.false_eq_true,if_false,opposite,load_sub,load_one] using hh
    · norm_num [side] at he
  · have hh := Shield.reserve h.on hc
    rw [shift_mean h.on.sc.hw]
    cases up <;> norm_num [side,focus,opposite,tot_sub,tot_one h.on.sc.hw] at hh ⊢ <;>
      linarith only [hh]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Directed.stock
