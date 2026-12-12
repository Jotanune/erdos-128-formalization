import Cubic.Tests

namespace L128.Bound23.Cubic
open Erdos128 Host Host.Plain Flags Universal Price Operator
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Grid := Array (Array (Array (Array (ℤ × ℤ))))
structure GridStore where
  ids : Array ℕ
  table : Grid

def Rule.grid (a : Rule) (z : Panel) : GridStore :=
  let ids := (Array.range 16).map a.f.id
  let ns := Array.range a.n
  ⟨ids, ns.map fun i => ns.map fun j => ns.map fun k => ns.map fun l =>
      (a.intValue z i j k l false,a.intValue z i j k l true)⟩

def GridStore.fetch (g : GridStore) (v : Tile) : ℤ :=
  let f := fun (i : ℕ) => g.ids[i]?.getD 0
  let p := (g.table[f v.x]?.getD #[])
  let q := p[f v.y]?.getD #[]
  let r := q[f v.z]?.getD #[]
  let u := r[f v.w]?.getD (0,0)
  if v.xy then u.2 else u.1

theorem fetch_ok {a : Rule} (ha : Sound a) (z : Panel) {v : Tile}
    (hi : v.x < 2^a.f.n) (hj : v.y < 2^a.f.n) (hk : v.z < 16) (hl : v.w < 16) :
    (a.grid z).fetch v = a.intValue z (a.f.id v.x) (a.f.id v.y) (a.f.id v.z) (a.f.id v.w) v.xy := by
  have hf := ha.shape
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq,each_iff] at hf
  rw [ha.four] at hf hi hj
  have h {i : ℕ} (hi : i < 16) : a.f.id i < a.n := (hf.2 i hi).1
  dsimp only [GridStore.fetch,Rule.grid]
  rw [on_grid _ _ (show v.x < 16 from hi),on_grid _ _ (show v.y < 16 from hj),
    on_grid _ _ hk,on_grid _ _ hl,
    on_grid _ _ (h hi),on_grid _ _ (h hj),on_grid _ _ (h hk),on_grid _ _ (h hl)]
  cases v.xy <;> rfl

def lines (C : GridStore) (xs : List ℕ) : ℤ :=
  xs.foldr (fun r z => (count r:ℤ)*C.fetch (dec (Price.value r)) + z) 0

theorem lines_real (C : GridStore) (xs : List ℕ) :
    (lines C xs : ℝ) =
      (xs.map fun r => (count r:ℝ)*(C.fetch (dec (Price.value r)):ℝ)).sum := by
  induction xs with
  | nil => simp [lines]
  | cons r rs ih =>
    rw [lines,List.foldr_cons,← lines,Int.cast_add,Int.cast_mul,Int.cast_natCast,ih]
    simp

def fits (sheet : Sheet) (a : Rule) (q : Quote) : Bool :=
  let X := a.grid a.lo
  let Y := a.grid a.hi
  decide (10000*a.lo.s=q.lo*a.H ∧ 10000*a.hi.s=q.hi*a.H) &&
    each 410 fun i =>
      let xs := (sheet i)[a.f.address]?.getD []
      (q.lower.signed i == lines X xs) && (q.upper.signed i == lines Y xs)

def confirms (sheet : Sheet) : List Rule → List Quote → Bool
  | [], [] => true
  | a::xs, b::ys => fits sheet a b && confirms sheet xs ys
  | _, _ => false

end L128.Bound23.Cubic
#print axioms L128.Bound23.Cubic.fetch_ok
