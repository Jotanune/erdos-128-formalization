import Bound23.Symmetry
import Even.Perms

/- Ordered root types and signatures of free positions. An edge always
   refers to a pair of positions, even if the underlying draws coincide. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags
open scoped Classical
set_option maxHeartbeats 1300000
abbrev Bits := ℕ → ℕ → Bool

def col (a : Bits) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => col a j i + (a i j).toNat * 2^i

def head (a : Bits) : ℕ → ℕ
  | 0 => 0
  | i+1 => head a i * 2^i + col a i i

def sym (a : Bits) (n : ℕ) : Prop :=
  (∀ i < n, a i i = false) ∧ (∀ i < n, ∀ j < n, a i j = a j i)

def pass (a : Bits) (n : ℕ) : Bool :=
  each n fun i => (!a i i) && each n fun j => a i j == a j i

variable {a b : Bits} {n i j g : ℕ}

theorem pass_ok (h : pass a n = true) : sym a n := by
  simp only [pass, each_iff, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩

theorem col_bound (a : Bits) (n j : ℕ) : col a j n < 2^n := by
  induction n with
  | zero => simp [col]
  | succ k ih => rw [col,pow_succ]; cases a k j <;> simp <;> omega

theorem col_inj : col a i n = col b j n ↔ ∀ k < n, a k i = b k j := by
  induction n with
  | zero => simp [col]
  | succ n ih =>
    rw [col,col,Nat.forall_lt_succ,← ih]
    have x := col_bound a n i
    have y := col_bound b n j
    cases a n i <;> cases b n j <;> simp <;> omega

theorem col_bit (hi : i < n) :
    (col a j n).testBit i = a i j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hb := col_bound a n j
    rw [col]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · have h := ih lt
      have e := Nat.testBit_mod_two_pow (col a j n + (a n j).toNat * 2^n) n i
      rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb,decide_eq_true lt,Bool.true_and] at e
      exact e.symm.trans h
    · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _
        (show 0 < 2^i by positivity), Nat.div_eq_of_lt hb, Nat.zero_add]
      cases a i j <;> decide

theorem head_inj : head a n = head b n ↔
    ∀ j < n, ∀ i < j, a i j = b i j := by
  induction n with
  | zero => simp [head]
  | succ n ih =>
    rw [head,head,Nat.forall_lt_succ,← ih,← col_inj]
    constructor
    · intro he
      have ha := col_bound a n n
      have hb := col_bound b n n
      have hc := congrArg (· % 2^n) he
      dsimp at hc
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hc
      rw [hc] at he
      exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel he),hc⟩
    · rintro ⟨he,hc⟩; rw [he,hc]

theorem same (ha : sym a n) (hb : sym b n) :
    head a n = head b n ↔ ∀ i < n, ∀ j < n, a i j = b i j := by
  rw [head_inj]
  constructor
  · intro h i hi j hj
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact h j hj i hl
    · rw [ha.1 i hi,hb.1 i hi]
    · rw [ha.2 _ hi _ hj,hb.2 _ hi _ hj,h i hi j hl]
  · exact fun h j hj i hi => h i (by omega) j hj

def seen (g d : ℕ) : Bits := fun i j =>
  let u := atPos d i
  let v := atPos d j
  edge g u v && edge g v u && (u != v)

theorem symmetric (g d n : ℕ) : sym (seen g d) n := by
  constructor
  · intro i _; simp [seen]
  · intro i _ j _
    apply Bool.eq_iff_iff.mpr
    simp only [seen,Bool.and_eq_true,bne_iff_ne]
    exact ⟨fun h => ⟨h.1.symm,Ne.symm h.2⟩,fun h => ⟨h.1.symm,Ne.symm h.2⟩⟩

theorem seen_adj {σ : Equiv.Perm (Fin 8)} {d : ℕ}
    (hs : ∀ i, (σ i).val = atPos d i.val) (i j : Fin 8) :
    (decoded g).Adj (σ i) (σ j) ↔ seen g d i.val j.val = true := by
  simp only [decoded,seen,Bool.and_eq_true,bne_iff_ne,← hs,Ne,Fin.ext_iff,and_assoc]

theorem signature {V : Type*} {G : SimpleGraph V} {r : ℕ → V} {v : V}
    (hn : n ≤ 6) (h : ∀ i < n, G.Adj (r i) v ↔ a i j = true) :
    rootMask n G r v = col a j n := by
  have he : ∑ i ∈ Finset.range n, incidence G (r i) v * 2^i = col a j n := by
    induction n with
    | zero => simp [col]
    | succ k ih =>
      rw [Finset.sum_range_succ,col,ih (by omega) (fun i hi => h i (by omega))]
      simp only [incidence,h k (by omega)]
      cases a k j <;> simp
  rw [rootMask,he]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (col_bound _ _ _) ?_)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hn

end L128.Bound23.Price
#print axioms L128.Bound23.Price.same
#print axioms L128.Bound23.Price.signature
