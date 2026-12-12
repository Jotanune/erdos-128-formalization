import Bound23.Lanes
import Universal.Terminal

/- An invariant of the six slots left by deleting an ordered pair.
There is no assumption that this statistic separates isomorphism types.
Any functions of the statistic give legitimate root weights. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Flags
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 512

abbrev Adj := ℕ → ℕ → Bool
abbrev Pos := Fin 8
def erase (A : Adj) (a b : ℕ) : Adj := fun i j =>
  if i == a || i == b || j == a || j == b then false else A i j

def degree (A : Adj) (i : ℕ) := sumN 8 fun j => if A i j then 1 else 0

def texture (A : Adj) : ℕ := sumN 8 fun i =>
  (4 + degree A i) * sumN 8 (fun j => if A i j then 4 + degree A j else 0)

/-- A code may assign any value to each of the forty coordinates.
The mask guarantees that adding 64 entries cannot cause a carry. -/
def token (q z : ℕ) : ℕ :=
  let word := (q >>> (10*z)) % 1024
  cut 40 256 (base^(word%64) + base^38 + base^39*(word/64))

def packet (q : ℕ) (A : Adj) (joint : Bool) (i j : ℕ) :=
  if i == j || (joint && !(A i j)) then 0 else token q (texture (erase A i j))

def histogram (q : ℕ) (A : Adj) (joint : Bool) :=
  sumN 8 fun i => sumN 8 (packet q A joint i)

def Aligned (A B : Adj) (σ : Equiv.Perm Pos) : Prop :=
  ∀ i j : Pos, A (σ i) (σ j) = B i j

theorem Aligned.eraseAt {A B : Adj} {σ : Equiv.Perm Pos} (h : Aligned A B σ)
    (a b : Pos) : Aligned (erase A (σ a) (σ b)) (erase B a b) σ := by
  intro i j
  simp only [erase,beq_iff_eq,Fin.val_inj,σ.injective.eq_iff,h i j,Bool.or_eq_true]

theorem sumN_perm {f g : ℕ → ℕ} (σ : Equiv.Perm Pos) (h : ∀ i : Pos, f (σ i) = g i) :
    sumN 8 f = sumN 8 g := by
  have aux : (sumN 8 f:ℝ) = (sumN 8 g:ℝ) := by
    rw [cast_sumN,cast_sumN,← Equiv.sum_comp σ (fun i : Pos => (f i:ℝ))]
    simp only [h]
  exact_mod_cast aux

theorem Aligned.degree_eq {A B : Adj} {σ : Equiv.Perm Pos} (h : Aligned A B σ) (i : Pos) :
    degree A (σ i) = degree B i := by
  apply sumN_perm σ
  intro j
  rw [h i j]

theorem Aligned.texture_eq {A B : Adj} {σ : Equiv.Perm Pos} (h : Aligned A B σ) :
    texture A = texture B := by
  apply sumN_perm σ
  intro i
  rw [h.degree_eq i]
  congr 1
  apply sumN_perm σ
  intro j
  rw [h i j,h.degree_eq j]

theorem Aligned.packet_eq {A B : Adj} {σ : Equiv.Perm Pos} (h : Aligned A B σ)
    (q : ℕ) (joint : Bool) (i j : Pos) :
    packet q A joint (σ i) (σ j) = packet q B joint i j := by
  simp only [packet,beq_iff_eq,Fin.val_inj,σ.injective.eq_iff,h i j,Bool.or_eq_true,
    (h.eraseAt i j).texture_eq]

theorem Aligned.histogram_eq {A B : Adj} {σ : Equiv.Perm Pos} (h : Aligned A B σ)
    (q : ℕ) (joint : Bool) : histogram q A joint = histogram q B joint := by
  apply sumN_perm σ
  intro i
  exact sumN_perm σ (h.packet_eq q joint i)

theorem packet_limit (q : ℕ) (A : Adj) (joint : Bool) (i j : ℕ) :
    limit 40 256 (packet q A joint i j) := by
  unfold packet
  split_ifs
  · intro k _
    simp [digit]
  · exact cut_bound (by decide +kernel) (by decide +kernel)

theorem sumN_digits {f : ℕ → ℕ} {u k : ℕ} (hf : ∀ i, limit 40 u (f i))
    (h : 8*u < base) (hk : k < 40) {n : ℕ} (hn : n ≤ 8) :
    digit (sumN n f) k = sumN n (fun i => digit (f i) k) ∧ digit (sumN n f) k ≤ n*u := by
  induction n generalizing k with
  | zero => simp [sumN,digit]
  | succ n ih =>
    have aux (j : ℕ) (hj : j < 40) : digit (sumN n f) j + digit (f n) j ≤ (n+1)*u := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ih hj (by omega)).2 (hf n _ hj).le
    rw [sumN,sumN,digit_add hk (fun j hj => lt_of_le_of_lt (aux j hj)
      (lt_of_le_of_lt (Nat.mul_le_mul_right u hn) h))]
    exact ⟨by rw [(ih hk (by omega)).1],aux k hk⟩

theorem histogram_digit {k : ℕ} (hk : k < 40) (q : ℕ) (A : Adj) (joint : Bool) :
    (digit (histogram q A joint) k:ℝ) =
      ∑ i : Pos, ∑ j : Pos, (digit (packet q A joint i j) k:ℝ) := by
  have H (i j : ℕ) (hj : j < 40) :=
    sumN_digits (packet_limit q A joint i) (by decide +kernel) hj (le_refl 8)
  have L (i : ℕ) : limit 40 2049 (sumN 8 (packet q A joint i)) := by
    intro j hj
    exact Nat.lt_succ_of_le (H i j hj).2
  rw [histogram,(sumN_digits L (by decide +kernel) hk (le_refl 8)).1,cast_sumN]
  exact Finset.sum_congr rfl fun i _ => by rw [(H i k hk).1,cast_sumN]

end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.Aligned.histogram_eq
#print axioms L128.Bound23.Lanes.Accord.histogram_digit

