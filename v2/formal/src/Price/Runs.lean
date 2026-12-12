import Price.Dispatch

namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def enc (x : Tile) : ℕ :=
  x.x + 64*(x.y + 64*(x.z + 64*(x.w + 64*(x.xy.toNat + 2*x.zw.toNat))))

def dec (a : ℕ) : Tile :=
  let b := a/64
  let c := b/64
  let d := c/64
  let e := d/64
  ⟨a%64,b%64,c%64,d%64,e%2 == 1,e/2 == 1⟩

theorem rev (u : Tile) (hx : u.x < 64) (hy : u.y < 64) (hz : u.z < 64) (hw : u.w < 64) :
    dec (enc u) = u := by
  obtain ⟨x,y,z,w,a,b⟩ := u
  dsimp only at hx hy hz hw
  cases a <;> cases b <;>
    simp only [dec,enc,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hz,Nat.div_eq_of_lt hw,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hw,Nat.zero_add] <;> rfl

theorem rev_tile (a : Bits) {n : ℕ} (h : n ≤ 6) : dec (enc (tile a n)) = tile a n := by
  have sm (i) : col a i n < 64 := (col_bound a n i).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  apply rev _ (sm _) (sm _) <;> simp only [tile] <;> split_ifs <;> first | apply sm | decide

def count (r : ℕ) := r / 67108864
def value (r : ℕ) := r % 67108864
def expand (rs : List ℕ) := rs.flatMap (fun x => List.replicate (count x) (value x))

def sameRuns (xs : List Tile) (rs : List ℕ) : Bool :=
  ((xs.map enc).mergeSort (fun a b => decide (a ≤ b))) == expand rs

def Respects (n g k : ℕ) (rs : List ℕ) : Prop :=
  ∀ F : Tile → ℝ, ((select n g k Even.perms).map F).sum =
    (rs.map fun x => (count x : ℝ) * F (dec (value x))).sum

theorem expand_sum (F : Tile → ℝ) (rs : List ℕ) :
    ((expand rs).map (fun i => F (dec i))).sum =
      (rs.map fun x => (count x : ℝ) * F (dec (value x))).sum := by
  induction rs with
  | nil => simp [expand]
  | cons x rs ih =>
    rw [show expand (x::rs) = List.replicate (count x) (value x) ++ expand rs from rfl]
    rw [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul,ih]
    simp

theorem runs_sound {n g k : ℕ} {rs : List ℕ} (hn : n ≤ 6)
    (h : sameRuns (select n g k Even.perms) rs = true) : Respects n g k rs := by
  intro F
  rw [← expand_sum F rs]
  rw [sameRuns,beq_iff_eq] at h
  rw [← h, ((List.mergeSort_perm _ _).map _).sum_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  obtain ⟨d,_,he⟩ := List.mem_filterMap.mp hu
  split_ifs at he
  · cases Option.some.inj he; simp only [Function.comp_apply,rev_tile _ hn]

abbrev Tray := Array (List ℕ)
def keys : Array ℕ :=
  #[0,17,27,4,21,6,7,0,260,2113,396,387,16780,2136,16660,8980,461,3235,9107,495,3815,16,
    276,8216,2389,10329,16845,24,28,16412,790,2202,1084,18586,403,462,974,9645,30,2203,463,
    31,62,92,2374]
def arity (j : ℕ) := if j < 7 then 4 else 6
def key (j : ℕ) := keys[j]?.getD 0
def want (n : ℕ) : Types := (if n = 4 then keys.extract 0 7 else keys.extract 7 45).foldl (fun a x => a.setIfInBounds x true)
  (Array.replicate (if n = 4 then 64 else 32768) false)

def test (g : ℕ) (b : Tray) : Bool :=
  let c := placed 4 g (want 4)
  let d := placed 6 g (want 6)
  each 45 fun j =>
    let k := key j
    let s := if j < 7 then c else d
    ((want (arity j))[k]?.getD false) && sameRuns (s[k]?.getD []) (b[j]?.getD [])

def Correct (g : ℕ) (b : Tray) : Prop :=
  ∀ j < 45, Respects (arity j) g (key j) (b[j]?.getD [])

theorem test_sound {g : ℕ} {b : Tray} (h : test g b = true) : Correct g b := by
  intro j hj
  have H := each_iff.mp h j hj
  simp only [Bool.and_eq_true] at H
  have hh : (want (arity j))[key j]? = some true := by
    have h₀ : (want (arity j))[key j]?.getD false = true := H.1
    cases he : (want (arity j))[key j]? <;> simp [he] at h₀
    simp [h₀]
  apply runs_sound (by unfold arity;split <;> decide)
  rw [← placed_correct hh]
  have he : placed (arity j) g (want (arity j)) =
      if j < 7 then placed 4 g (want 4) else placed 6 g (want 6) := by
    unfold arity; split <;> rfl
  rw [he]
  exact H.2

end L128.Bound23.Price
#print axioms L128.Bound23.Price.test_sound
