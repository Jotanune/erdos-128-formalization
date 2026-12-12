import ThirdLedger
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

structure Circle (n k : ℕ) where
  npos : 0<n
  kpos : 0<k
  f : ℕ→ℕ
  mono : Monotone f
  lap : ∀ i,f (i+n)=f i+(3*k-1)

namespace Circle
variable (c : Circle n k)

def near (i j : ℕ) : ℝ:=if c.f j<c.f i+k then 1 else 0
def far (i j : ℕ) : ℝ:=if c.f i+k≤c.f j then 1 else 0
def length (i : ℕ) := ∑ j∈Ico i (i+n),c.near i j

theorem near_far (i j : ℕ) : c.near i j+c.far i j=1:=by
  by_cases e : c.f j<c.f i+k
  · simp [near,far,e,not_le.mpr e]
  · simp [near,far,e,le_of_not_gt e]

theorem near_shift (i j : ℕ) : c.near (i+n) (j+n)=c.near i j:=by
  unfold near;rw [c.lap,c.lap]
  exact if_congr (by omega) rfl rfl

theorem periodic (i : ℕ) : c.length (i+n)=c.length i:=by
  unfold length
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  apply sum_congr rfl
  intro j _
  rw [show i+n+j=i+j+n by omega,c.near_shift]

def count (i j : ℕ) : ℝ := if i≤j then c.near i j else c.near i (j+n)
theorem length_count {i} (hi : i<n) : c.length i = ∑ j∈range n,c.count i j :=by
  have p : (∑ j∈Ico n (i+n),c.near i j) = ∑ j∈Ico 0 i,c.count i j:=by
    rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,zero_add]
    apply sum_congr rfl
    intro j hj
    rw [count,if_neg (not_le.mpr (mem_range.mp hj)),Nat.add_comm n j]
  have q : (∑ j∈Ico i n,c.near i j) = ∑ j∈Ico i n,c.count i j:=by
    apply sum_congr rfl
    intro j hj
    exact (if_pos (mem_Ico.mp hj).1).symm
  unfold length
  rw [←sum_Ico_consecutive _ hi.le (by omega : n≤ i+n),p,q,add_comm]
  rw [sum_Ico_consecutive _ (by omega : 0≤ i) hi.le,Nat.Ico_zero_eq_range]

theorem complement (i j : ℕ) (e : i<j) :
    c.count i j+c.count j i+(if c.f i+k≤c.f j ∧ c.f j<c.f i+2*k then (1:ℝ) else 0)=1:=by
  rw [count,count,if_pos e.le,if_neg e.not_ge]
  have h:=c.kpos
  unfold near
  rw [c.lap]
  split_ifs <;> norm_num <;> omega
end Circle

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.near_far
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.near_shift
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.periodic
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.length_count
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.complement
