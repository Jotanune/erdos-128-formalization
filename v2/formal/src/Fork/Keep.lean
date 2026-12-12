import Fork.Pricing

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

def without (t : Blend) := Blend.sub 16 (.fixed 1) (.mul 16 2 1 t)

def keepTest (s : Stamp) (p t : Blend) :=
  bounded s t && below s t p && independent s t

def retainAll (s : Stamp) (p t : Blend) : List Monomial :=
  let v := Blend.sub 16 p t
  let m := without t
  let d := shift p
  [⟨2,1,massPair s v m,gap s p⟩,
   ⟨-92,1000,massPair s v d,massPair s (.fixed 1) (.fixed 1)⟩,
   ⟨-1,1,massPair s m d,edgePair s v v⟩]

def retainOne (s : Stamp) (p t z : Blend) : List Monomial :=
  [⟨1,1,massPair s (without t) z,gap s p⟩,
   ⟨-46,1000,massPair s (shift p) z,massPair s (.fixed 1) (.fixed 1)⟩]

def basic (s : Stamp) (p z : Blend) : List Monomial :=
  let d := shift p
  [⟨1,1,massPair s (.fixed 1) z,gap s p⟩,
   ⟨-92,1000,massPair s (.fixed 1) z,massPair s d (.fixed 1)⟩,
   ⟨-46,1000,massPair s (.fixed 1) z,massPair s d d⟩]

def light (s : Stamp) (p z : Blend) : List Monomial :=
  let d := shift p
  [⟨1,1,massPair s (.fixed 1) z,gap s p⟩,
   ⟨-46,1000,massPair s (.fixed 1) z,massPair s d d⟩,
   ⟨-1,1,massPair s d z,edgePair s (.fixed 1) (.fixed 1)⟩,
   ⟨92,1000,massPair s d z,massPair s (.fixed 1) (.fixed 1)⟩]

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small : Bool} {p t : Blend} {z : Boost}

theorem light_valid (h : Directed G w r s small false p) (hz : z.valid s=true) :
    0 ≤ total s G w r (light s p (z.factor small false p)) := by
  have hd := h.dir
  norm_num [side] at hd
  have hh := mul_nonneg (h.factor hz) (h.sel.light h.on.sc.toScope (by linarith only [hd]))
  simp only [light,single,last,h.pair,h.gap,h.square,tot_one h.on.sc.hw,load_one]
  norm_num
  linarith only [hh]

variable (h : Directed G w r s small true p)
include h

theorem top_signed : 0 ≤ tot G w r (shift p) := by simpa [side] using h.dir

theorem basic_valid (hz : z.valid s=true) :
    0 ≤ total s G w r (basic s p (z.factor small true p)) := by
  have hh := mul_nonneg (h.factor hz) (h.sel.heavy h.on.sc.toScope (top_signed h))
  simp only [basic,single,last,h.pair,h.gap,tot_one h.on.sc.hw]
  norm_num
  linarith only [hh]

theorem keep_bound (hk : keepTest s p t=true) :
    Subweight (load G w r p) (load G w r t) ∧ density G (load G w r t)=0 := by
  simp only [keepTest,Bool.and_eq_true] at hk
  exact ⟨fun i => ⟨(h.on.sub hk.1.1 i).1,h.on.order hk.1.2 i⟩,h.on.empty hk.2⟩

theorem without_tot (t : Blend) :
    tot G w r (without t)=1-2*tot G w r t := by
  rw [without,tot_sub,tot_one h.on.sc.hw,tot_mul _ _ _ _ (by decide : 0<1)]
  norm_num

theorem retainOne_valid (hk : keepTest s p t=true) (hz : z.valid s=true) :
    0 ≤ total s G w r (retainOne s p t (z.factor small true p)) := by
  obtain ⟨ha,he⟩ := keep_bound h hk
  have hh := mul_nonneg (h.factor hz) (h.sel.keep h.on.sc.toScope (top_signed h) ha he)
  simp only [retainOne,single,last,h.pair,h.gap,tot_one h.on.sc.hw,without_tot h]
  norm_num
  unfold tot at hh ⊢
  linarith only [hh]

theorem retainAll_valid (hk : keepTest s p t=true) :
    0 ≤ total s G w r (retainAll s p t) := by
  obtain ⟨ha,he⟩ := keep_bound h hk
  have hh := h.sel.full h.on.sc.toScope (top_signed h) ha he
  dsimp only at hh
  simp only [retainAll,single,last,h.pair,h.gap,h.square,tot_one h.on.sc.hw,without_tot h]
  norm_num
  unfold tot at hh ⊢
  simp only [load_sub]
  linarith only [hh]

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.retainAll_valid
#print axioms L128.Bound23.Price.Fork.retainOne_valid
#print axioms L128.Bound23.Price.Fork.light_valid
#print axioms L128.Bound23.Price.Fork.basic_valid
