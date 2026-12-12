import Operator.Reader
import Price.Atlas

/- Split the integer observation into two tables indexed by the two
   disjoint pairs of free positions. This factorisation is exact even
   when a sampled graph vertex occurs more than once. -/
namespace L128.Bound23.Operator
open Universal Erdos128 Host Host.Plain Flags PSD Price
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Cache where
  width : ℕ
  l : Array Trio
  r : Array Trio

def nil3 : Trio := ⟨0,0,0⟩
def Cache.value (c : Cache) (x : Tile) : ℤ :=
  let a := x.x+c.width*(x.y+c.width*x.xy.toNat)
  let b := x.z+16*x.w
  product3 (c.l[a]?.getD nil3) (c.r[b]?.getD nil3)
def remember (f : Base) (p : Part) (s : Layer) : Cache :=
  let k := 2^f.n
  ⟨k,(Array.range (2*k*k)).map fun a => left3 s (a%k) ((a/k)%k) (a/k/k == 1),
    (Array.range 256).map fun a => right3 f p (a%16) (a/16)⟩

theorem on_grid {α : Type} (x : ℕ → α) (d : α) {i n : ℕ} (h : i < n) :
    (((Array.range n).map x)[i]?).getD d = x i := by
  simp [Array.getElem?_eq_getElem,h]

theorem remember_ok (f : Base) (p : Part) (s : Layer) {x : Tile}
    (hi : x.x < 2^f.n) (hj : x.y < 2^f.n) (hk : x.z < 16) (hm : x.w < 16) :
    (remember f p s).value x = price s f p x := by
  let k := 2^f.n
  change x.x < k at hi
  change x.y < k at hj
  have ha : x.x + k*(x.y+k*x.xy.toNat) < 2*k*k := by
    have hu : x.y + k*x.xy.toNat < 2*k := by cases x.xy <;> simp only [Bool.toNat_false,
      Bool.toNat_true,mul_one,mul_zero] <;> omega
    calc
      _ < k+k*(x.y+k*x.xy.toNat) := by omega
      _ = k*(x.y+k*x.xy.toNat+1) := by ring
      _ ≤ k*(2*k) := Nat.mul_le_mul_left k hu
      _ = 2*k*k := by ring
  have hb : x.z+16*x.w < 256 := by omega
  have hp : 0 < k := by omega
  unfold Cache.value remember
  dsimp only
  rw [on_grid _ _ ha,on_grid _ _ hb]
  change product3 (left3 s ((x.x+k*(x.y+k*x.xy.toNat))%k)
    ((x.x+k*(x.y+k*x.xy.toNat))/k%k) ((x.x+k*(x.y+k*x.xy.toNat))/k/k == 1)) _ = _
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,
    Nat.add_mul_div_left _ _ (by decide : 0 < 16),Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,
    Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,
    zero_add,price]
  cases x.xy <;> rfl

theorem sampled {f : Base} {i : ℕ} {a : Tile} (ha : a ∈ contents f.field i) :
    a.x < 2^f.n ∧ a.y < 2^f.n ∧ a.z < 16 ∧ a.w < 16 := by
  obtain ⟨u,_,h⟩ := List.mem_filterMap.mp ha
  split_ifs at h
  · cases Option.some.inj h
    refine ⟨col_bound _ _ _,col_bound _ _ _,?_,?_⟩ <;>
      simp only [tile] <;> split_ifs with he
    · rw [he]; exact col_bound _ 4 _
    · decide
    · rw [he]; exact col_bound _ 4 _
    · decide

def lines (C : Cache) (xs : List ℕ) : ℤ :=
  xs.foldr (fun r z => (count r:ℤ)*C.value (dec (Price.value r)) + z) 0

theorem lines_real (C : Cache) (xs : List ℕ) :
    (lines C xs : ℝ) =
      (xs.map fun r => (count r:ℝ)*(C.value (dec (Price.value r)):ℝ)).sum := by
  induction xs with
  | nil => simp [lines]
  | cons r rs ih =>
    rw [lines,List.foldr_cons,← lines,Int.cast_add,Int.cast_mul,Int.cast_natCast,ih]
    simp

theorem invoice {f : Base} (hf : f.test = true) {c : Part} {t : Layer} {k : ℕ} {s h : ℚ}
    (ht : t.fits f c s h k = true) {sheet : Sheet} (hs : Proof 0 410 sheet)
    (i : ℕ) (hi : i < 410) :
    (lines (remember f c t) ((sheet i)[f.address]?.getD []) : ℝ) =
      ((contents f.field i).map (fun a => 4*(k:ℝ)^2*literal f c s h a)).sum := by
  simp only [Base.test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have H := hs i (Nat.zero_le _) hi f.address hf.1.1.1
  have eq : pattern f.field = key f.address := hf.1.1.2.2.2.symm
  have hh : contents f.field i = select (arity f.address) (book8.get i) (key f.address) Even.perms := by
    rw [contents,eq];rfl
  rw [lines_real,← H (fun a => ((remember f c t).value a:ℝ)),← hh]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sampled ha
  rw [remember_ok _ _ _ h₁ h₂ h₃ h₄]
  exact identity ht h₁ h₂

end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.invoice
