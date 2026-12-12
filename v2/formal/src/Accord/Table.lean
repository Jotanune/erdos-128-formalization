import Accord.Physical
import Bound23.TermReader

/- Each host contributes one ordered-deletion histogram of root types
and one histogram restricted to edge deletions. The final coordinates
are the total and the sum of residual edge counts. The two numerical
relations used for these last columns are checked host by host. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 512

def lane (x i : ℕ) := (x >>> (bits*i)) % base

theorem lane_eq (x i : ℕ) : lane x i = digit x i := by
  rw [lane,digit,base,Nat.shiftRight_eq_div_pow,pow_mul]

def findWord : List ℕ → ℕ → ℕ
  | [],_ => 0
  | x::_,0 => x
  | _::xs,k+1 => findWord xs k

structure Board where
  code : ℕ
  words : List ℕ

def bound : ℕ := 2^20

def Board.col (b : Board) (k : ℕ) (joint : Bool) :=
  cut book8.size bound (findWord b.words (2*k + (if joint then 1 else 0)))

def Board.line (b : Board) (i : ℕ) (joint : Bool) : Bool :=
  let v := histogram b.code (edge (book8.get i)) joint
  each 40 fun k => lane v k == lane (b.col k joint) i

def Board.inspect (b : Board) (i : ℕ) : Bool :=
  b.line i false && b.line i true &&
    (lane (b.col 38 false) i == 56) &&
    (lane (b.col 39 false) i == 15*lane (b.col 38 true) i)

def Board.runs (b : Board) (lo len : ℕ) : Bool :=
  each len (fun d => b.inspect (lo + d))

def Board.Valid (b : Board) := ∀ i < book8.size, b.inspect i = true

variable {b : Board} {k i : ℕ}

theorem Board.append {j u v : ℕ} (a : b.runs j u = true) (c : b.runs (j+u) v = true) :
    b.runs j (u+v) = true := by
  simp only [runs,each_iff] at a c ⊢
  intro i hi
  by_cases h : i < u
  · exact a i h
  · rw [show j+i=j+u+(i-u) by omega]
    exact c _ (by omega)

theorem Board.full (h : b.runs 0 book8.size = true) : b.Valid := by
  simpa only [runs,each_iff,Nat.zero_add,Valid] using h

theorem Board.digits (hb : b.Valid) (hi : i < book8.size) (hk : k < 40) (joint : Bool) :
    digit (b.col k joint) i =
    digit (histogram b.code (edge (book8.get i)) joint) k := by
  have H := hb _ hi
  simp only [inspect,line,Bool.and_eq_true,each_iff,beq_iff_eq,lane_eq] at H
  cases joint
  · exact (H.1.1.1 k hk).symm
  · exact (H.1.1.2 k hk).symm

theorem Board.limited (b : Board) (k : ℕ) (joint : Bool) :
    limit book8.size bound (b.col k joint) :=
  cut_bound (by decide +kernel) (by decide +kernel)

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

def mean (tf : TriangleFree G) (w : V → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range book8.size, (plain tf).P w i * (digit x i:ℝ)

theorem mean_nonneg (tf : TriangleFree G) (hw : Normalized w) (x : ℕ) :
    0 ≤ mean tf w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg ((plain tf).nonneg hw i) (Nat.cast_nonneg _)

theorem mean_const (tf : TriangleFree G) (hw : Normalized w) :
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i = 1 := by
  simpa only [mul_one,lawMean_const (normalized_iid hw _)] using
    (plain tf).average w (fun _ => 1)

theorem Board.lift (hb : b.Valid) (hk : k < 40) (tf : TriangleFree G) (w : V → ℝ)
    (joint : Bool) :
    mean tf w (b.col k joint) =
    ∑ i ∈ Finset.range book8.size, (plain tf).P w i * observed b.code k joint i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Board.digits hb (Finset.mem_range.mp hi) hk,observed]

theorem Board.factor (hb : b.Valid) (hk : k < 40) (tf : TriangleFree G) (hw : Normalized w) :
    mean tf w (b.col k true) = density G w * mean tf w (b.col k false) := by
  rw [Board.lift hb hk,Board.lift hb hk,law_of_pair tf hw b.code hk]

theorem Board.edges (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w) :
    mean tf w (b.col 38 true) = 56 * density G w := by
  have mass : mean tf w (b.col 38 false) = 56 := by
    calc
      _ = ∑ i ∈ Finset.range book8.size, (plain tf).P w i * 56 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have H := hb _ (Finset.mem_range.mp hi)
        simp only [inspect,Bool.and_eq_true,beq_iff_eq,lane_eq] at H
        rw [H.1.2]
        norm_num
      _ = _ := by rw [← Finset.sum_mul,mean_const tf hw,one_mul]
  rw [Board.factor hb (by decide) tf hw,mass,mul_comm]

theorem Board.disjoint_pairs (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w) :
    mean tf w (b.col 39 true) = 840 * density G w ^ 2 := by
  have mass : mean tf w (b.col 39 false) = 15 * mean tf w (b.col 38 true) := by
    rw [mean,mean,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have H := hb _ (Finset.mem_range.mp hi)
    simp only [inspect,Bool.and_eq_true,beq_iff_eq,lane_eq] at H
    rw [H.2]
    push_cast
    ring
  rw [Board.factor hb (by decide) tf hw,mass,Board.edges hb tf hw]
  ring

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.Board.factor
#print axioms L128.Bound23.Lanes.Accord.Board.edges
#print axioms L128.Bound23.Lanes.Accord.Board.disjoint_pairs

