import R3_Extremum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Field
namespace SparseHalfSuite.Pairs
noncomputable section
theorem balance_pair {u v t : ℝ} (hu : 0 ≤ u) (hv : u < v) (ht : 0 < t) :
    u*min t v < ((u+v)/2)*min t ((u+v)/2) := by
  let m := (u+v)/2
  have um : u<m := by dsimp [m]; linarith
  by_cases a : t≤m
  · rw [min_eq_left (show t≤v by dsimp [m] at a; linarith),min_eq_left a]
    exact mul_lt_mul_of_pos_right um ht
  · rw [min_eq_right (le_of_not_ge a)]
    calc
      _ ≤ u*v := mul_le_mul_of_nonneg_left (min_le_right _ _) hu
      _ < _ := by dsimp [m]; nlinarith only [sq_pos_of_pos (sub_pos.mpr hv)]

theorem pair_purchase {z z' m : ℝ} (hz : 1/10 ≤ z) (hs : z+z'=1/5)
    (hm : 1/5 < m) :
    (1/2-m-z ≤ 2*z' → m*(1/2-m-z)/2 ≤ 1/50-(m-1/5)^2/2) ∧
    (2*z' < 1/2-m-z → m*(1/2-m-z-z') = 1/50-(m-1/10)*(m-1/5) ∧
      m*(1/2-m-z-z') < 1/50) := by
  have p := mul_nonneg (show 0≤m by linarith) (show 0≤z-1/10 by linarith)
  have q := mul_pos (show 0<m-1/10 by linarith) (sub_pos.mpr hm)
  constructor
  · intro _; nlinarith
  · intro _
    rw [show 1/2-m-z-z'=3/10-m by linarith]
    exact ⟨by ring,by nlinarith⟩

/-- All indices have positive mass. In the first equality case their common mass is one
and their total is three; in the second there is exactly one index. -/
theorem scalar {ι : Type} (x : ι → ℝ) (s : ℝ) (s0 : 0≤s) (s2 : s≤2)
    (pos : ∀ i,0<x i) (cap : ∀ i,x i≤2)
    (pair : ∀ i j,i≠j → x i+x j≤2) (sm : Summable x) (total : ∑' i,x i ≤ 3) :
    let bill := ∑' i,x i*min s (x i)
    bill ≤ 2+s ∧ (bill=2+s →
      (s=1 ∧ (∀ i,x i=1) ∧ ∑' i,x i=3) ∨
      (s=2 ∧ ∃ j,x j=2 ∧ ∀ i,i=j)) := by
  classical
  dsimp only
  let f := fun i => x i*min s (x i)
  have f0 i : 0≤f i := mul_nonneg (pos i).le (le_min s0 (pos i).le)
  have fs : Summable f := Summable.of_nonneg_of_le f0
    (fun i => mul_le_mul_of_nonneg_left (min_le_left _ _) (pos i).le) (sm.mul_right s)
  by_cases big : ∃ j,1<x j
  · obtain ⟨j,hq⟩ := big
    let q := x j
    let c := q*min s q-q*(2-q)
    let g := fun i => x i*(2-q) + if i=j then c else 0
    have cs : Summable (fun i : ι => if i=j then c else 0) := summable_of_ne_finset_zero
      (s := {j}) (fun i h => if_neg (by simpa using h))
    have gs : Summable g := (sm.mul_right _).add cs
    have fg i : f i ≤ g i := by
      by_cases h : i=j
      · subst i; simp [f,g,c,q]
      · simp only [g,if_neg h,add_zero]
        exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by dsimp [q];linarith [pair i j h])) (pos i).le
    have up := fs.tsum_le_tsum fg gs
    change ∑' i,f i ≤ ∑' i,(x i*(2-q) + if i=j then c else 0) at up
    have single : (∑' i : ι, if i=j then c else 0)=c := by
      rw [tsum_eq_single j (fun i h => if_neg h),if_pos rfl]
    rw [Summable.tsum_add (sm.mul_right _) cs,tsum_mul_right,single] at up
    have q2 : q≤2 := cap j
    have rem := mul_le_mul_of_nonneg_right total (show 0≤2-q by linarith)
    have bound : ∑' i,f i ≤ q*min s q+(2-q)*(3-q) := by dsimp [c] at up; nlinarith only [up,rem]
    have q1 : 1<q := hq
    have both : q*min s q+(2-q)*(3-q) ≤ 2+s ∧
        (2+s≤q*min s q+(2-q)*(3-q) → q=2 ∧ s=2) := by
      by_cases h : q≤s
      · rw [min_eq_right h]
        have p := mul_nonneg (show 0≤q-1 by linarith) (show 0≤2-q by linarith)
        refine ⟨by nlinarith,?_⟩
        intro eq
        have z : (q-1)*(2-q)=0 := by nlinarith
        rcases mul_eq_zero.mp z with z|z <;> constructor <;> linarith
      · rw [min_eq_left (le_of_not_ge h)]
        have p := mul_nonneg (show 0≤q-1 by linarith) (show 0≤4-s-q by linarith)
        refine ⟨by nlinarith,?_⟩
        intro eq
        have z : (q-1)*(4-s-q)=0 := by nlinarith
        rcases mul_eq_zero.mp z with z|z <;> constructor <;> linarith
    refine ⟨bound.trans both.1,fun eq => Or.inr ?_⟩
    obtain ⟨eqQ,eqS⟩ := both.2 (eq ▸ bound)
    refine ⟨eqS,j,eqQ,fun i => ?_⟩
    by_contra h
    have pp := pair i j h
    change x j=2 at eqQ
    linarith [pos i]
  · have q1 i : x i ≤ 1 := le_of_not_gt (fun h => big ⟨i,h⟩)
    have dom i : f i ≤ x i := mul_le_of_le_one_right (pos i).le ((min_le_right _ _).trans (q1 i))
    have up := fs.tsum_le_tsum dom sm
    have u := fs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (min_le_left s (x i)) (pos i).le) (sm.mul_right s)
    rw [tsum_mul_right] at u
    have three := mul_le_mul_of_nonneg_right total s0
    have split : s≤1 ∨ 1≤s := le_total _ _
    refine ⟨by rcases split with h|h <;> linarith,fun eq => Or.inl ?_⟩
    change ∑' i,f i = 2+s at eq
    have se : s=1 := by linarith
    refine ⟨se,fun i => ?_,by linarith⟩
    by_contra h
    have less : x i < 1 := lt_of_le_of_ne (q1 i) h
    have strict : f i < x i := mul_lt_of_lt_one_right (pos i) ((min_le_right _ _).trans_lt less)
    have lt := fs.tsum_lt_tsum dom strict sm
    linarith
end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.balance_pair
#print axioms SparseHalfSuite.Pairs.pair_purchase
#print axioms SparseHalfSuite.Pairs.scalar
