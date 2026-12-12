import Projection.Deposit.Basics
import Projection.Deposit.Geometry

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
def combine (s : Chart) (p : ℕ→ℚ) : Poly :=
  cat ((List.range s.n).map fun i=>scale (p i) (X i))
def Chart.balance (s : Chart) : Poly := if s.sc then 1 else combine s (fun _=>1)
def Chart.density (s : Chart) : Poly :=
  if s.sc then C (s.lo/10000)+scale (s.Δ/10000) (X 20)
  else scale ((s.lo+s.hi:ℚ)/20000) s.balance + scale (s.Δ/20000) (X 20)
def Chart.proportion (s : Chart) (b : Bool) (i : ℕ) : ℚ := s.part b i/(s.den:ℚ)
def Chart.mass (s : Chart) (b : Bool) :=
  if s.sc then (if b then X 1 else 1-X 1) else combine s (s.proportion b)
def Chart.imbalance (s : Chart) (b : Bool) :=
  if s.sc then scale 2 (s.mass b)-1 else combine s (fun i=>2*s.proportion b i-1)
def Chart.corner (s : Chart) (b : Bool) (j : ℕ) :=
  combine s (fun i=>if (s.code i).testBit j then s.proportion b i else 0)
def Chart.axis (s : Chart) (b : Bool) : Axis :=
  ⟨s.balance,s.density,s.imbalance b,X (cost b),X (cost (!b))⟩
def Chart.z (_s : Chart) (b : Bool) := if b then X 3 else X 4
def Chart.face (s : Chart) (b : Bool) : Face :=
  ⟨s.mass b,s.z b,X (cost b),X (charge b),X (cross b),s.density-X 21-X 22⟩

theorem combined (x : Assignment) (s : Chart) (p : ℕ→ℚ) :
    value x (combine s p) = ∑ i ∈ Finset.range s.n,(p i:ℝ)*x i := by
  simp only [combine,value_cat,List.map_map,Function.comp_def,value_scale,value_X]
  generalize s.n=n
  induction n with
  | zero=>simp
  | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp

namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
omit [Fintype V] in
theorem side_load (b : Bool) (v : V) :
    load s G w r (side b) v=w v*(s.proportion b (s.rank (Fork.mask G r v)):ℝ) := by
  unfold load Fork.load Chart.proportion
  rw [s.entry _ _ (Fork.mask_lt G r v)]
  cases b <;> norm_num [Chart.column,side]

include h
theorem bucket (hs : s.sc=false) (i : ℕ) (hi : i<s.n) (v : V) :
    load s G w r i v=(if i=s.rank (Fork.mask G r v) then w v else 0) := by
  have ht:=lt_of_lt_of_le hi h.limits.1
  have hp:(s.den:ℝ)≠0:=by exact_mod_cast s.den_pos.ne'
  unfold load Fork.load
  rw [s.entry _ _ (Fork.mask_lt G r v)]
  simp only [Chart.column,ht,↓reduceIte,hs,Bool.false_eq_true]
  split <;> simp [hp]

theorem average (hs : s.sc=false) (p : ℕ→ℚ) :
    value (field s G w r) (combine s p)=
    ∑ v,w v*(p (s.rank (Fork.mask G r v)):ℝ) := by
  rw [combined]
  calc
    _ = ∑ i ∈ Finset.range s.n,∑ v,(p i:ℝ)*load s G w r i v := by
      refine Finset.sum_congr rfl fun i hi=>?_
      rw [←Finset.mul_sum]
      have ht:=lt_of_lt_of_le (Finset.mem_range.mp hi) h.limits.1
      rw [field,if_pos ht];rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _=>?_
      rw [Finset.sum_eq_single (s.rank (Fork.mask G r v))]
      · rw [h.bucket hs _ (h.code v).1,if_pos rfl,mul_comm]
      · intro i hi he
        rw [h.bucket hs _ (Finset.mem_range.mp hi),if_neg he,mul_zero]
      · exact fun hn=>False.elim (hn (Finset.mem_range.mpr (h.code v).1))

theorem balanced : value (field s G w r) s.balance=1 := by
  unfold Chart.balance
  split
  · exact value_one _
  · rename_i hsc
    rw [h.average (Bool.eq_false_iff.mpr hsc)]
    simpa using h.live.sc.hw.2
end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.combined
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.side_load
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.bucket
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.average
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.balanced
