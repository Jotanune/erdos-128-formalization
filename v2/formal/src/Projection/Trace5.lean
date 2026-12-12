import Projection.Ink
import Projection.Colour5
import Projection.Markers5
import Projection.CheckedF
import Projection.CheckedD

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


/-- Sum of integer products over ordered splits. No half-factor is lost
when a product lies on the diagonal. -/
def subtotal (k : Blocks) (xs : List Marker) (index : Marker→ℕ×ℕ) : ℤ :=
  (xs.map fun g=>let z:=index g; k.cost z.1 z.2).sum

theorem subtotal_cast (k : Blocks) (xs : List Marker) (index : Marker→ℕ×ℕ) :
    (subtotal k xs index:ℝ)=frameTotal xs index (fun i j=>k.cost i j) := by
  simp [subtotal,frameTotal,Int.cast_sum,List.map_map,Function.comp_def]

def five (k : Blocks) (i : ℕ) :=
  subtotal k marked5 (tie 5 2 book7 palette5 (pivotF i))

variable [Fintype V] (tf : TriangleFree G) (hw : Normalized w)
include hw in
theorem five_positive {k : Blocks} (h : k.Marked 0 k.grids.size) :
    0 ≤ expect tf w level9 (fun i=>five k i) := by
  simp only [five,subtotal_cast]
  have hx : Located 7 book7 h9 frame711 pivotF 0 h9.size := by
    rw [size9];exact Witnessed.located provedF
  exact frame_positive tf hw level9 marks5 hx seen5 (Blocks.positive h)

def Small.supported (k : Small) (l u : ℕ) :=
  ∀ i,l≤i→i<u→five k.kernel i≤84*stack k.vector (readD i)

def Small.test (k : Small) (l u : ℕ) : Bool :=
  each (u-l) fun d=>let i:=l+d; decide (five k.kernel i≤84*stack k.vector (readD i))

variable {k : Small} {l t u : ℕ}
theorem small_test (h : k.test l u=true) : k.supported l u := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  simp only [Nat.add_sub_of_le hl,decide_eq_true_eq] at he
  exact he

theorem Small.supported.join (h : k.supported l t) (f : k.supported t u) : k.supported l u := by
  intro i hl hu
  rcases lt_or_ge i t with he|he
  · exact h i hl he
  · exact f i he hu

include hw in
theorem Small.nonnegative (h : k.kernel.Marked 0 k.kernel.grids.size) (r : k.supported 0 1897) :
    0 ≤ expect tf w start8 (fun i=>k.vector i) := by
  have he : expect tf w level9 (fun i=>five k.kernel i) ≤
      expect tf w level9 (fun i=>84*charges (fun j=>k.vector j) (fun _=>1) (D i)) := by
    apply expect_mono tf level9 hw
    intro i hi
    rw [size9] at hi
    rw [←stack_cast,←memoD i (Nat.zero_le _) hi]
    exact_mod_cast r i (Nat.zero_le _) hi
  rw [expect_mul,meanD tf hw] at he
  have hn := five_positive tf hw h
  linarith only [hn,he]

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.subtotal_cast
#print axioms L128.Bound23.Price.Projection.five_positive
#print axioms L128.Bound23.Price.Projection.small_test
#print axioms L128.Bound23.Price.Projection.Small.supported.join
#print axioms L128.Bound23.Price.Projection.Small.nonnegative
