import Price.Head

/- An exhaustive partition of the orders of one representative. A column
   is a bit mask, not a histogram of injective vertex maps. Unused types
   may be discarded, but the key for the requested type has to be active. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Tile where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  xy : Bool
  zw : Bool

def tile (a : Bits) (n : ℕ) : Tile :=
  ⟨col a n n, col a (n+1) n,
    if n = 4 then col a 6 n else 0,
    if n = 4 then col a 7 n else 0,
    a n (n+1), if n = 4 then a 6 7 else false⟩

abbrev Trays := Array (List Tile)
abbrev Types := Array Bool

def insert (n g : ℕ) (active : Types) (d : ℕ) (s : Trays) : Trays :=
  let a := seen g d
  let k := head a n
  if active[k]?.getD false then s.modify k (fun xs => tile a n :: xs) else s

def split (n g : ℕ) (active : Types) (ds : List ℕ) : Trays :=
  ds.foldr (insert n g active) (Array.replicate active.size [])

def select (n g k : ℕ) (ds : List ℕ) : List Tile :=
  ds.filterMap (fun d => if head (seen g d) n = k then some (tile (seen g d) n) else none)

variable {n g k : ℕ} {active : Types}

theorem split_correct (hk : active[k]? = some true) (ds : List ℕ) :
    (split n g active ds)[k]? = some (select n g k ds) := by
  induction ds with
  | nil =>
    have h : k < active.size := (Array.getElem?_eq_some_iff.mp hk).choose
    simp [split,select,h]
  | cons d ds ih =>
    change (insert n g active d (split n g active ds))[k]? = _
    by_cases he : head (seen g d) n = k
    · simp [insert,select,he,hk,Array.getElem?_modify,ih]
    · by_cases hf : active[head (seen g d) n]?.getD false = true
      · simp only [insert,hf,if_true,Array.getElem?_modify,he,if_false,ih]
        simp [select,he]
      · simp only [insert,hf,if_false,ih]
        simp [select,he]
        exact ih

def placed (n g : ℕ) (active : Types) := split n g active Even.perms

theorem placed_correct (hk : active[k]? = some true) (n g : ℕ) :
    ((placed n g active)[k]?).getD [] = select n g k Even.perms := by
  rw [placed,split_correct hk];rfl

theorem map_sum_get {α : Type*} (F : α → ℝ) (ds : List α) :
    (ds.map F).sum = ∑ i : Fin ds.length, F (ds.get i) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,ih]
    exact (Fin.sum_univ_succ (n := ds.length) (fun i => F ((d::ds).get i))).symm

theorem select_sum (F : Tile → ℝ) (n g k : ℕ) (ds : List ℕ) :
    ((select n g k ds).map F).sum =
      (ds.map fun d => if head (seen g d) n = k then F (tile (seen g d) n) else 0).sum := by
  induction ds with
  | nil => simp [select]
  | cons d ds ih =>
    unfold select at *
    by_cases h : head (seen g d) n = k <;> simp [h,ih]

theorem selected (F : Tile → ℝ) (J : Equiv.Perm (Fin 8) → ℝ)
    (same : ∀ d, ∀ σ : Equiv.Perm (Fin 8), (∀ i, (σ i).val = atPos d i.val) →
        (if head (seen g d) n = k then F (tile (seen g d) n) else 0) = J σ) :
    ((select n g k Even.perms).map F).sum = ∑ σ, J σ := by
  obtain ⟨e,he⟩ := Even.perms_equiv
  rw [select_sum,map_sum_get]
  exact Fintype.sum_equiv e _ _ fun i => same _ (e i) (he i)

end L128.Bound23.Price
#print axioms L128.Bound23.Price.placed_correct
#print axioms L128.Bound23.Price.selected
