import Price.Distribution
import Marginal.Fee
import Erdos128.WeightedMantel

/- The signed minor supported on three of the 410 hosts. A vertex is
   eligible precisely when its full six-bit signature is 3, 20 or 40.
   Mantel applies to its restriction, including zero total mass. -/
namespace L128.Bound23.Price.Trio
open Erdos128 Host Host.Plain Universal Universal.Terminal Lanes Cover Flags
open scoped Classical
set_option maxHeartbeats 1300000

def matching : Field := ⟨6,1108169199648,1,1,⟨1,0⟩,⟨1,1⟩,.one⟩
theorem matching_ok : pass (edge matching.edges) matching.roots = true := by decide +kernel
theorem shape : matching.roots = arity 9 ∧ pattern matching = key 9 := by decide +kernel

def selected (x : ℕ) := x == 3 || x == 20 || x == 40
def marker (x : Tile) : ℤ :=
  if selected x.x && selected x.y then (if x.xy then -1 else 1) else 0
def tally (xs : List ℕ) :=
  xs.foldr (fun r z => (count r:ℤ)*marker (dec (value r)) + z) 0

def row (j : ℕ) : ℤ := if j = 40 then 1 else if j = 106 then 2 else if j = 262 then -1 else 0
def marks (s : Sheet) : Bool :=
  each 410 fun i => tally ((s i)[9]?.getD []) == 12*row i
def accepted (s : Slab) (x : Lanes.Term) :=
  each s.panel.nodes fun i =>
    each 410 (fun j => readCell x i j == row j) ||
    each 410 (fun j => readCell x i j == 0)

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
def eligible (G : SimpleGraph V) (r : ℕ → V) (i : V) : ℝ :=
  if selected (rootMask 6 G r i) then 1 else 0

omit [Fintype V] in
theorem marker_id (G : SimpleGraph V) (r : ℕ → V) (p : V × V) :
    (marker (samplePair G r p):ℝ) =
      eligible G r p.1 * eligible G r p.2 - 2*edgeMoment G (eligible G r) p := by
  simp only [marker,samplePair,eligible,edgeMoment,decide_eq_true_eq,Bool.and_eq_true]
  split_ifs <;> norm_num <;> tauto

theorem physical (tf : TriangleFree G) (hw : Normalized w) (r : ℕ → V) :
    0 ≤ onPair G w r (fun x => (marker x:ℝ)) := by
  have hn : ∀ v, 0 ≤ purchased w (eligible G r) v := by
    intro v
    apply mul_nonneg (hw.1 v)
    unfold eligible;split <;> norm_num
  have h := weighted_mantel G tf _ hn
  simp only [onPair,marker_id]
  rw [lawMean_sub,lawMean_smul,edge_average,independent]
  change 0 ≤ (∑ i, purchased w (eligible G r) i) * (∑ i, purchased w (eligible G r) i) - _
  linarith only [h]

theorem scale (xs : List ℕ) :
    (tally xs:ℝ) = (xs.map (fun x => (count x:ℝ)*(marker (dec (value x)):ℝ))).sum := by
  induction xs with
  | nil => simp [tally]
  | cons r rs ih =>
    rw [tally,List.foldr_cons,← tally,Int.cast_add,Int.cast_mul,Int.cast_natCast,ih]
    simp

theorem signed {s : Sheet} (hs : Proof 0 410 s) (hm : marks s = true)
    (tf : TriangleFree G) (hw : Normalized w) :
    0 ≤ ∑ j ∈ Finset.range book8.size, (plain tf).P w j * (row j:ℝ) := by
  have he (j : ℕ) (hj : j < 410) :
      ((contents matching j).map (fun a => (marker a:ℝ))).sum = 12*(row j:ℝ) := by
    have H := hs j (Nat.zero_le _) hj 9 (by decide)
    have h := beq_iff_eq.mp (each_iff.mp hm j hj)
    rw [contents,shape.1,shape.2,H (fun a => (marker a:ℝ)),← scale,h]
    push_cast;rfl
  have hh := conditional_six (f:=matching) hw rfl (fun a => (marker a:ℝ))
    (fun r _ => physical tf hw r)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 12 by norm_num)
  refine (mul_nonneg (show (0:ℝ) ≤ 40320 by norm_num) hh).trans_eq ?_
  rw [← transport tf w matching_ok (.inr rfl),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj),mul_left_comm]

theorem usable {q : Slab} {x : Lanes.Term}
    (tf : TriangleFree G) (w : V → ℝ)
    (hs : q.panel.hosts = 410) (hb : q.support.lo < q.support.hi)
    (hr : Holds q.support (density G w))
    (h : 0 ≤ ∑ j ∈ Finset.range book8.size, (plain tf).P w j * (row j:ℝ))
    (ha : accepted q x = true) :
    0 ≤ valueAt q tf w x := by
  apply single_nodes tf w hs hb hr
  intro i hi
  have both := each_iff.mp ha i hi
  simp only [Bool.or_eq_true] at both
  rcases both with he|hz
  · apply single_scaled tf w (k:=1) zero_lt_one _ h
    intro j hj
    rw [beq_iff_eq.mp (each_iff.mp he j hj),one_mul]
  · unfold bill
    exact le_of_eq (Finset.sum_eq_zero fun j hj => by
      rw [beq_iff_eq.mp (each_iff.mp hz j (Finset.mem_range.mp hj)),Int.cast_zero,mul_zero]).symm

end
end L128.Bound23.Price.Trio
#print axioms L128.Bound23.Price.Trio.physical
#print axioms L128.Bound23.Price.Trio.signed
#print axioms L128.Bound23.Price.Trio.usable
