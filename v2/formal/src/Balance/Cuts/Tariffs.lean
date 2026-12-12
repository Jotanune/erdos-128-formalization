import Balance.Cuts.Moments

/- The two marked degree tests and the three balanced selections all
use the same seven positions. The two degree masks select a star and
a complete bipartite graph. In the latter the second vertex has five
possible positions, and the formula fixes the first of these. -/
namespace L128.Balance.Cuts
open Erdos128 Flags
open scoped Classical
set_option maxHeartbeats 800000

abbrev Links := Fin 7 → Fin 7 → Bool
def yes (p : Bool) : ℤ := if p then 1 else 0

def degreeFee (a b c d e f g h j : Bool) : ℤ :=
  if b && c && d && e then
    (if a then 6*5448623422 else 0) +
    (if f && g && h && j then 30*550535257 else 0)
  else 0

def degree (s : Links) : ℤ :=
  degreeFee (s 0 1) (s 0 2) (s 0 3) (s 0 4) (s 0 5)
    (s 1 2) (s 1 3) (s 1 4) (s 1 5) * (1-3*yes (s 0 6))

def activate (k : Rule) (a b c : Bool) : Bool :=
  match k with
  | .one => !a && !b && !c
  | .two => a
  | .three => a && !b && !c

def gated (k : Rule) (s : Links) : ℤ :=
  if activate k (s 0 1) (s 0 2) (s 1 2) then
    let atSlot := fun j => tag k (s 0 j) (s 1 j) (s 2 j)
    cut (atSlot 3) (atSlot 4) (atSlot 5) (atSlot 6) (s 3 4)
  else 0

def invoice (s : Links) : ℤ :=
  degree s + 6027862*gated .one s + 4356505257*gated .two s + 50180470434*gated .three s

theorem fee_nn (a b c d e f g h j : Bool) :
    0 ≤ (degreeFee a b c d e f g h j:ℝ) := by
  unfold degreeFee
  split_ifs <;> norm_num

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

def edgeTest (G : SimpleGraph V) (x y : V) := decide (G.Adj x y)
def observed (G : SimpleGraph V) (x : Fin 7 → V) : Links :=
  fun i j => edgeTest G (x i) (x j)

theorem degree_mean (hw : Normalized w) (hd : ∀ i, weightedDegree G w i ≤ 1/3) (a : V) :
    0 ≤ lawMean (iid w 1) (fun x => ((1-3*yes (edgeTest G a (x 0)):ℤ):ℝ)) := by
  rw [one_mean hw (fun i => ((1-3*yes (edgeTest G a i):ℤ):ℝ))]
  have hh : lawMean w (fun x => (yes (edgeTest G a x):ℝ))=weightedDegree G w a := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj a x <;> simp [h,yes,edgeTest]
  simp only [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,lawMean_sub,
    lawMean_const hw,lawMean_smul,hh]
  linarith only [hd a]

theorem degree_nn (hw : Normalized w) (hd : ∀ i, weightedDegree G w i ≤ 1/3) :
    0 ≤ lawMean (iid w 7) (fun x => (degree (observed G x):ℝ)) := by
  rw [split_mean (a:=6) (b:=1)]
  refine Finset.sum_nonneg fun x _ => mul_nonneg ((normalized_iid hw _).1 x) ?_
  let e := fun i j => edgeTest G (x i) (x j)
  let a := degreeFee (e 0 1) (e 0 2) (e 0 3) (e 0 4) (e 0 5)
    (e 1 2) (e 1 3) (e 1 4) (e 1 5)
  change 0 ≤ lawMean (iid w 1) (fun y => ((a*(1-3*yes (edgeTest G (x 0) (y 0))):ℤ):ℝ))
  simp only [Int.cast_mul]
  rw [lawMean_smul]
  exact mul_nonneg (fee_nn _ _ _ _ _ _ _ _ _) (degree_mean hw hd _)

theorem gated_nn (tf : TriangleFree G) (hw : Normalized w)
    (hd : ∀ i, weightedDegree G w i ≤ 1/3) (hn : ¬Three G w) (k : Rule) :
    0 ≤ lawMean (iid w 7) (fun x => (gated k (observed G x):ℝ)) := by
  rw [split_mean (a:=3) (b:=4)]
  refine Finset.sum_nonneg fun x _ => mul_nonneg ((normalized_iid hw _).1 x) ?_
  let a := activate k (edgeTest G (x 0) (x 1)) (edgeTest G (x 0) (x 2)) (edgeTest G (x 1) (x 2))
  let f := mark G k (x 0) (x 1) (x 2)
  change 0 ≤ lawMean (iid w 4) (fun y => ((if a then cut (f (y 0)) (f (y 1)) (f (y 2)) (f (y 3))
    (decide (G.Adj (y 0) (y 1))) else 0:ℤ):ℝ))
  by_cases ha : a=true
  · simp only [ha,if_true,cut_mean hw]
    exact purchase tf hw hd hn _ _ _ _
  · simp only [if_neg ha,Int.cast_zero,lawMean_const (normalized_iid hw _),le_rfl]

theorem physical (tf : TriangleFree G) (hw : Normalized w)
    (hd : ∀ i, weightedDegree G w i ≤ 1/3) (hn : ¬Three G w) :
    0 ≤ lawMean (iid w 7) (fun x => (invoice (observed G x):ℝ)) := by
  simp only [invoice,Int.cast_add,Int.cast_mul,Int.cast_ofNat,lawMean_add,lawMean_smul]
  exact add_nonneg (add_nonneg (add_nonneg (degree_nn hw hd)
    (mul_nonneg (by norm_num) (gated_nn tf hw hd hn .one)))
    (mul_nonneg (by norm_num) (gated_nn tf hw hd hn .two)))
    (mul_nonneg (by norm_num) (gated_nn tf hw hd hn .three))

end
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.degree_nn
#print axioms L128.Balance.Cuts.gated_nn
#print axioms L128.Balance.Cuts.physical

