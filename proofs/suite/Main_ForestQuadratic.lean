import Main_ForestSiteLaw
import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

def quadraticTail (b t : ℝ) : ℕ→ℝ→ℝ→ℝ
  | 0, _, hi => hi
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if 0<8*m+b ∧ t≤4*m^2+b*m then quadraticTail b t k lo m
    else quadraticTail b t k m hi

/-- Only the upper endpoint is used; the lower endpoint need not be below the true moment. -/
theorem quadratic_tail_encloses {n b t : ℝ} (pay : 4*n^2+b*n≤t) (k : ℕ) (lo hi : ℝ) (cap : n≤hi) :
    n≤quadraticTail b t k lo hi := by
  induction k generalizing lo hi with
  | zero => exact cap
  | succ k induction =>
    rw [quadraticTail]
    split
    next test =>
      apply induction
      by_contra! h
      let m := (lo+hi)/2
      have pos := mul_pos (show 0<n-m from sub_pos.mpr h) (show 0<4*n+4*m+b by dsimp [m];linarith [test.1])
      dsimp [m] at pos;nlinarith only [pos,test.2,pay]
    next other => exact induction _ _ cap

theorem quadratic_tail_feasible {n b t : ℝ} (nn : 0≤n) (pay : 4*n^2+b*n≤t) :
    (0≤b → 0≤t) ∧ -b^2/16≤t := by
  constructor
  · intro nonnegative;nlinarith only [mul_nonneg nonnegative nn,sq_nonneg n,pay]
  · nlinarith only [sq_nonneg (8*n+b),pay]

/-- Every legal coefficient enclosure bounds the same moment of the physical shore. -/
theorem enclosed_negative_moment {I : Type} [Fintype I] (ν d : V I) (law : capacities ν)
    (d0 : ∀ i,0≤d i) {q b B t v : ℝ} (q0 : 0≤q) (B0 : 0≤B)
    (k : ℕ) (pay : let n := average ν (fun i=>max 0 (q-d i));4*n^2+b*n≤t)
    (variance : v≤t+B*average ν (fun i=>max 0 (q-d i))) :
    let n := average ν (fun i=>max 0 (q-d i))
    let hi := quadraticTail b t k 0 q
    (0≤b → 0≤t) ∧ -b^2/16≤t ∧ n≤hi ∧ v≤t+B*hi := by
  intro n hi
  have n0 : 0≤n := sum_nonneg (fun i _=>mul_nonneg (law.1 i) (le_max_left _ _))
  have cap : n≤q := by
    have bound := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left
      (max_le q0 (show q-d i≤q by linarith [d0 i])) (law.1 i))
    simpa only [←sum_mul,law.2,one_mul] using bound
  have result := quadratic_tail_encloses pay k 0 q cap
  have test := quadratic_tail_feasible n0 pay
  exact ⟨test.1,test.2,result,variance.trans (add_le_add_left (mul_le_mul_of_nonneg_left result B0) _)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.quadratic_tail_encloses
#print axioms SparseHalfSuite.Cuts.quadratic_tail_feasible
#print axioms SparseHalfSuite.Cuts.enclosed_negative_moment
