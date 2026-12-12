import Projection.Binder
import Projection.CheckedF
import Projection.CheckedD
import Projection.Deletion.deckR00000

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes

/-- An affine eight-site charge. Its inferred density is always the
    density of the input graph, including on the endpoints of a slab. -/
structure Affine where
  constant : Ordinate
  linear : Ordinate

namespace Affine
def value (f : Affine) (ρ : ℝ) (i : ℕ) := (f.constant i:ℝ)+ρ*f.linear i

variable [Fintype V] (tf : TriangleFree G) (w : V→ℝ)
def Good (f : Affine) := 0 ≤ expect tf w start8 (f.value (density G w))
end Affine

structure Unlinked where
  a : Ordinate
  b : Ordinate

namespace Unlinked
/-- The order-nine normalization of the two incidence factors is
    8! on singleton deletions and 7! on ordered edge deletions. -/
def majorant (p : Unlinked) (i : ℕ) :=
  40320*stack p.a (readD i)+5040*edgeSum p.b (readF i)
def lower (p : Unlinked) : Affine :=
  ⟨fun i=>8*p.a i,fun i=>stack p.b (readR i)⟩
def test (p : Unlinked) (H : Ordinate) :=
  each 1897 fun i=>decide (H i≤p.majorant i)

variable {p : Unlinked} [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
include hw in
theorem sound {H : Ordinate} (ht : p.test H=true)
    (hh : 0 ≤ expect tf w level9 (fun i=>(H i:ℝ))) :
    Affine.Good tf w p.lower := by
  let A:=fun i=>(p.a i:ℝ)
  let B:=fun i=>(p.b i:ℝ)
  have he : expect tf w level9 (fun i=>(H i:ℝ)) ≤
      expect tf w level9 (fun i=>40320*charges A (fun _=>1) (D i)+
        5040*charges B byEdge (F i)) := by
    apply expect_mono tf level9 hw
    intro i hi
    rw [size9] at hi
    rw [show A=fun j=>(p.a j:ℝ) from rfl,show B=fun j=>(p.b j:ℝ) from rfl]
    rw [←stack_cast,←edgeSum_cast,←memoD i (Nat.zero_le _) hi,←memoF i (Nat.zero_le _) hi]
    have hm:=of_decide_eq_true (each_iff.mp ht i hi)
    exact_mod_cast hm
  have hr : expect tf w start8 (p.lower.value (density G w)) =
      expect tf w start8 (fun i=>8*A i+density G w*charges B (fun _=>1) (R i)) := by
    apply expect_eq
    intro i hi
    rw [size8] at hi
    dsimp only [lower,Affine.value,A,B]
    rw [deckR00000 i (Nat.zero_le _) hi,stack_cast]
    push_cast; rfl
  rw [expect_add,expect_mul,expect_mul,meanD tf hw,meanF tf hw] at he
  unfold Affine.Good
  rw [hr,expect_add,expect_mul,expect_mul,meanR tf hw]
  linarith only [hh,he]

end Unlinked

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Unlinked.sound
