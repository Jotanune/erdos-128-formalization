import Fork.Pricing

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 1500000

structure Supply where
  v : Blend
  protection : Shield

namespace Supply

def test (s : Stamp) (up : Bool) (p : Blend) (small : Bool) (a : Supply) :=
  bounded s a.v && below s a.v (focus up p) && a.protection.valid s small (focus up p) a.v

def stock (s : Stamp) (up : Bool) (p : Blend) (a : Supply) (z : Blend) (free : Bool) :
    List Monomial :=
  let d := shift p
  [⟨2,1,massPair s z a.v,gap s p⟩,
   ⟨-2,1,massPair s z d,edgePair s p a.v⟩,
   ⟨if free then 0 else 4*side up,27,massPair s z d,massPair s d d⟩]

def even (s : Stamp) (p : Blend) (a : Supply) : List Monomial :=
  let d := shift p
  [⟨4,1,massPair s a.v a.v,gap s p⟩,
   ⟨-4,1,massPair s a.v d,edgePair s p a.v⟩,
   ⟨1,1,massPair s d d,edgePair s a.v a.v⟩]

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {a : Supply}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend} {z : Boost}
variable (h : Directed G w r s small up p) (ha : test s up p small a=true)

include h ha

theorem sufficient :
    Stock w (load G w r p) (load G w r a.v) (tot G w r (shift p))
      (side up) (2*tot G w r a.v) := by
  simp only [test,Bool.and_eq_true] at ha
  exact h.stock ha.2 ha.1.1 ha.1.2

theorem even_valid : 0 ≤ total s G w r (even s p a) := by
  have hw := (sufficient h ha).proportion h.sel h.on.sc.toScope
  simp only [even,single,last,h.pair,h.gap,h.square,h.edge]
  norm_num
  linarith only [hw]

theorem stock_valid (bcl : Selection.Partitions.{u}) (hz : z.valid s=true)
    {free : Bool} (hr : free=true → independent s a.v=true) :
    0 ≤ total s G w r (stock s up p a (z.factor small up p) free) := by
  have hw := sufficient h ha
  have hv := h.factor hz
  simp only [stock,single,last,h.pair,h.gap,h.edge]
  cases free
  · have hh := mul_nonneg hv (hw.cubic h.sel h.on.sc.toScope bcl)
    cases up <;> norm_num [side] at hh ⊢ <;> linarith only [hh]
  · have hh := mul_nonneg hv (hw.free_cost h.sel h.on.sc.toScope (h.on.empty (hr rfl)))
    norm_num
    linarith only [hh]

end Supply
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Supply.stock_valid
#print axioms L128.Bound23.Price.Fork.Supply.even_valid
