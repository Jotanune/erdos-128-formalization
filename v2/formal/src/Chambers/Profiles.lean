import Chambers.Frames
import Chambers.Book5

/-! The 102 occurrences of five-root quota inequalities. The labels of the
five sampled positions need not be distinct. The assertion holds before
restricting the sample to the specified root pattern. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal
universe u

theorem fifth_valid {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (bcl : Selection.Partitions.{u}) (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000))
    (hr : 59/200 ≤ density G w ∧ density G w ≤ 157107/500000)
    (i : ℕ) (hi : i < 102) (r : ℕ → V) :
    let h := (fifth i).cook
    let t := (10000*density G w - 2950)/247
    0 ≤ onFour 5 G w r (fun u =>
      (1-t)^2*(h.price 0 u:ℝ) + 2*t*(1-t)*(h.price 1 u:ℝ) + t^2*(h.price 2 u:ℝ)) :=
  (fifth_accept i hi).east bcl tf hw ce hr r

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.fifth_valid
