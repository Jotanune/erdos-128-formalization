import Bound23.Field
namespace L128.Bound23.Bank
open Erdos128

abbrev Library := ℕ → Field
def Good (f : Library) := ∀ n, (f n).Valid
def join (k : ℕ) (f g : Library) (i : ℕ) := if i < k then f i else g i

theorem leaf {u : Field} (hu : u.Valid) : Good (fun _ => u) := fun _ => hu
theorem node {u v : Library} (k : ℕ) (hu : Good u) (hv : Good v) : Good (join k u v) := by
  intro i
  unfold join
  split_ifs
  · exact hu i
  · exact hv i

def compatible (x : Point) (f : Field) : Bool :=
  match f.weighting with
  | .one => decide (x.p.k = 0)
  | .square _ => decide (x.p.k = 0 ∧ x.root = 0)
  | .matrix _ => decide (x.root = 0)

def linked (f : Library) (r : Rule) : Bool :=
  decide (r.f < 649) && compatible r.left (f r.f) && compatible r.right (f r.f) &&
  match r.inner with
  | none => true
  | some (_,_,x) => compatible x (f r.f)

end L128.Bound23.Bank
