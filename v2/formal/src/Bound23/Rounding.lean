import Bound23.Lanes
import Verify.Ceiling

/- Each lane has 416 bits. The primitive signed coefficients occupy
   the low 248 bits, with the sign of the multiplier absorbed. The
   claimed rounded summands start at bit 248. Width checks on *both*
   remainders turn two packed equalities into the exact ceiling test. -/
namespace L128.Bound23.Lanes
open L128.Ceiling
set_option exponentiation.threshold 512
set_option maxHeartbeats 1300000

def offset : ℕ := 2^247
def center : ℕ := 2^114
def Vmax : ℕ := 2^248
def Qmax : ℕ := 2^116
def Rmax : ℕ := 2^292
def maxCost : ℕ := 2^413
def decimal : ℕ := 10^30

structure Term where
  group : ℕ
  ident : ℕ
  negative : Bool
  num : ℕ
  den : ℕ
  word : ℕ

namespace Term

def t (a : Term) := a.num * decimal
def K (a : Term) := center * a.den + offset*a.t
def inputs (a : Term) (n : ℕ) := cut n Vmax a.word
def outputs (a : Term) (n : ℕ) := cut n Qmax (a.word >>> 248)
def lhs (a : Term) (n : ℕ) := a.outputs n * a.den + a.inputs n * a.t
def rem (a : Term) (n : ℕ) := a.lhs n - ones n * a.K
def slack (a : Term) (n : ℕ) := ones n * (a.den-1) - a.rem n
def test (n : ℕ) (a : Term) : Bool :=
  decide (0 < a.den ∧ a.den < Rmax ∧ a.K < maxCost ∧
    Qmax*a.den < maxCost ∧ Vmax*a.t < maxCost ∧ 0 < a.num) &&
  (a.lhs n == ones n * a.K + a.rem n) &&
  (ones n * (a.den-1) == a.rem n + a.slack n) &&
  (cut n Rmax (a.rem n) == a.rem n) &&
  (cut n Rmax (a.slack n) == a.slack n)

def value (a : Term) (n i : ℕ) : ℤ :=
  (offset:ℤ) - digit (a.inputs n) i
def ceiling (a : Term) (n i : ℕ) : ℤ :=
  (digit (a.outputs n) i:ℤ) - center
def primitive (a : Term) (n i : ℕ) : ℤ :=
  if a.negative then -a.value n i else a.value n i
def multiplier (a : Term) : ℤ := if a.negative then -(a.num:ℤ) else a.num
def charged (a : Term) (n i : ℕ) := a.primitive n i * a.multiplier

variable {a : Term} {n i : ℕ}

theorem charge (a : Term) (n i : ℕ) : a.charged n i = a.value n i * a.num := by
  unfold charged primitive multiplier
  split_ifs <;> ring

theorem input_bound (a : Term) (n : ℕ) : limit n Vmax (a.inputs n) :=
  cut_bound (by decide +kernel) (by decide +kernel)

theorem output_bound (a : Term) (n : ℕ) : limit n Qmax (a.outputs n) :=
  cut_bound (by decide +kernel) (by decide +kernel)

theorem gap_limit {r : ℕ} (h : cut n Rmax r = r) : limit n Rmax r :=
  h ▸ (cut_bound (x:=r) (n:=n) (c:=Rmax) (by decide +kernel) (by decide +kernel))

theorem positive (h : test n a = true) : 0 < a.den := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1

theorem digits (h : test n a = true) (hi : i < n) :
    digit (a.outputs n) i * a.den + digit (a.inputs n) i * a.t =
      a.K + digit (a.rem n) i ∧ digit (a.rem n) i < a.den := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hd,hb,hc,ho,hv,_⟩,he⟩,hs⟩,hr⟩,hl⟩ := h
  have hh : maxCost < base := by decide +kernel
  have hh' : Rmax < base := by decide +kernel
  have h1 : limit n maxCost (a.outputs n*a.den) := by
    intro j hj
    rw [(a.output_bound n).scale (ho.trans hh) hj]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (a.output_bound n j hj).le) ho
  have h2 : limit n maxCost (a.inputs n*a.t) := by
    intro j hj
    rw [(a.input_bound n).scale (hv.trans hh) hj]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (a.input_bound n j hj).le) hv
  have h3 : limit n maxCost (ones n*a.K) := by
    intro j hj
    rw [broadcast hj (hc.trans hh)]
    exact hc
  constructor
  · have hh0 := congrArg (fun z => digit z i) he
    change digit (a.outputs n*a.den + a.inputs n*a.t) i = digit (ones n*a.K+a.rem n) i at hh0
    rw [h1.add h2 (by decide +kernel) hi,h3.add (gap_limit hr) (by decide +kernel) hi,
      (a.output_bound n).scale (ho.trans hh) hi,(a.input_bound n).scale (hv.trans hh) hi,
      broadcast hi (hc.trans hh)] at hh0
    exact hh0
  · have hh0 := congrArg (fun z => digit z i) hs
    dsimp only at hh0
    rw [broadcast hi (by omega),(gap_limit hr).add (gap_limit hl) (by decide +kernel) hi] at hh0
    omega

theorem exact_remainder (h : test n a = true) (hi : i < n) :
    a.ceiling n i * a.den = a.charged n i * decimal + digit (a.rem n) i ∧
    digit (a.rem n) i < a.den := by
  obtain ⟨he,hb⟩ := digits h hi
  unfold K t at he
  have H := congrArg (fun z : ℕ => (z:ℤ)) he
  push_cast at H
  refine ⟨?_,hb⟩
  rw [charge,ceiling,value]
  linarith only [H]

theorem exact_ceiling (h : test n a = true) (hi : i < n) :
    rounded decimal a.den (a.charged n i) (a.ceiling n i) = true := by
  rw [rounded,decide_eq_true_eq]
  obtain ⟨he,hb⟩ := exact_remainder h hi
  have hh : (digit (a.rem n) i:ℤ) < a.den := by exact_mod_cast hb
  refine ⟨positive h,?_,?_⟩
  · linarith only [he,hh]
  · linarith only [he,Int.ofNat_nonneg (digit (a.rem n) i)]

end Term
end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.Term.digits
#print axioms L128.Bound23.Lanes.Term.exact_ceiling
