import Main_Core
import Mathlib.Data.Finset.Sort
open Finset
namespace SparseHalfSuite.Coarea
noncomputable section

/-- Exact integral of a step function on successive intervals (a,b], taking its
value at the right endpoint. All the profiles used below vanish beyond the last knot. -/
def integral : List ℝ→ℝ→(ℝ→ℝ)→ℝ
  | [],_,_ => 0
  | x::xs,a,F => (x-a)*F x+integral xs x F

def indicator (b t : ℝ) : ℝ := if t≤b then 1 else 0

theorem beyond {xs : List ℝ} {a b : ℝ} (sorted : (a::xs).Pairwise (·≤·)) (after : b≤a) :
    integral xs a (indicator b)=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    have ax := le x List.mem_cons_self
    rw [integral,ih tail (after.trans ax),add_zero]
    by_cases active : x≤b
    · have eq : x=a := le_antisymm (active.trans after) ax
      simp [eq]
    · simp [indicator,active]

theorem interval_length {xs : List ℝ} {a b : ℝ} (sorted : (a::xs).Pairwise (·≤·))
    (start : a≤b) (hit : b∈xs ∨ b=a) : integral xs a (indicator b)=b-a := by
  induction xs generalizing a with
  | nil => simp at hit;rw [hit];simp [integral]
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    have ax := le x List.mem_cons_self
    rcases hit with h|rfl
    · rcases List.mem_cons.mp h with rfl|later
      · rw [integral,beyond tail le_rfl];simp [indicator]
      · have xb := (List.pairwise_cons.mp tail).1 b later
        rw [integral,ih tail xb (Or.inl later)];simp [indicator,xb]
    · rw [beyond sorted le_rfl];ring

theorem weighted_integral {J : Type} (S : Finset J) (p : J→ℝ) (F : J→ℝ→ℝ)
    (xs : List ℝ) (a : ℝ) :
    integral xs a (fun t=>∑ j∈S,p j*F j t)=∑ j∈S,p j*integral xs a (F j) := by
  induction xs generalizing a with
  | nil => simp [integral]
  | cons x xs ih =>
    simp only [integral,ih,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro j _;ring

theorem difference_integral (F G : ℝ→ℝ) (xs : List ℝ) (a : ℝ) :
    integral xs a (fun t=>F t-G t)=integral xs a F-integral xs a G := by
  induction xs generalizing a with
  | nil => simp [integral]
  | cons x xs ih => rw [integral,ih,integral,integral];ring

def edgeProfile (x y : ℝ) : ℝ→ℝ :=
  if 0≤x*y then indicator (max (x^2) (y^2)) else
  fun t=>indicator (max (x^2) (y^2)) t-indicator (min (x^2) (y^2)) t

theorem edge_length {xs : List ℝ} (sorted : ((0:ℝ)::xs).Pairwise (·≤·)) (x y : ℝ)
    (hx : x^2∈xs) (hy : y^2∈xs) :
    integral xs 0 (edgeProfile x y)=
      if 0≤x*y then max (x^2) (y^2) else max (x^2) (y^2)-min (x^2) (y^2) := by
  have length (s : ℝ) (plus : 0≤s) (hit : s∈xs) := interval_length sorted plus (Or.inl hit)
  have hi := length _ ((sq_nonneg x).trans (le_max_left _ _))
    (show max (x^2) (y^2)∈xs by rcases le_total (x^2) (y^2) with h|h <;> simp [h,hx,hy])
  have lo := length _ (le_min (sq_nonneg x) (sq_nonneg y))
    (show min (x^2) (y^2)∈xs by rcases le_total (x^2) (y^2) with h|h <;> simp [h,hx,hy])
  unfold edgeProfile
  split_ifs
  · simpa using hi
  · rw [difference_integral,hi,lo];ring

theorem edge_inequality (x y : ℝ) :
    (if 0≤x*y then max (x^2) (y^2) else max (x^2) (y^2)-min (x^2) (y^2)) ≤
      |x+y| * (|x|+|y|) := by
  rcases le_total 0 x with xp|xn <;> rcases le_total 0 y with yp|yn
  · rw [if_pos (mul_nonneg xp yp),abs_of_nonneg xp,abs_of_nonneg yp,abs_of_nonneg (add_nonneg xp yp)]
    apply max_le <;> nlinarith only [sq_nonneg x,sq_nonneg y,mul_nonneg xp yp]
  · by_cases s : 0≤x*y
    · have z := le_antisymm (mul_nonpos_of_nonneg_of_nonpos xp yn) s
      rcases mul_eq_zero.mp z with rfl|rfl <;> simp [sq_abs,pow_two,abs_mul_self] <;> apply mul_self_nonneg
    · rw [if_neg s,abs_of_nonneg xp,abs_of_nonpos yn]
      rcases le_total 0 (x+y) with h|h
      · have order : y^2≤x^2 := by nlinarith only [mul_nonneg h (sub_nonneg.mpr (yn.trans xp))]
        rw [max_eq_left order,min_eq_right order,abs_of_nonneg h];ring_nf; rfl
      · have order : x^2≤y^2 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (yn.trans xp))]
        rw [max_eq_right order,min_eq_left order,abs_of_nonpos h];ring_nf; rfl
  · by_cases s : 0≤x*y
    · have z := le_antisymm (mul_nonpos_of_nonpos_of_nonneg xn yp) s
      rcases mul_eq_zero.mp z with rfl|rfl <;> simp [sq_abs,pow_two,abs_mul_self] <;> apply mul_self_nonneg
    · rw [if_neg s,abs_of_nonpos xn,abs_of_nonneg yp]
      rcases le_total 0 (x+y) with h|h
      · have order : x^2≤y^2 := by nlinarith only [mul_nonneg h (sub_nonneg.mpr (xn.trans yp))]
        rw [max_eq_right order,min_eq_left order,abs_of_nonneg h];ring_nf; rfl
      · have order : y^2≤x^2 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (xn.trans yp))]
        rw [max_eq_left order,min_eq_right order,abs_of_nonpos h];ring_nf; rfl
  · rw [if_pos (mul_nonneg_of_nonpos_of_nonpos xn yn),abs_of_nonpos xn,abs_of_nonpos yn,abs_of_nonpos (add_nonpos xn yn)]
    apply max_le <;> nlinarith only [sq_nonneg x,sq_nonneg y,mul_nonneg_of_nonpos_of_nonpos xn yn]

end
end SparseHalfSuite.Coarea
#print axioms SparseHalfSuite.Coarea.beyond
#print axioms SparseHalfSuite.Coarea.interval_length
#print axioms SparseHalfSuite.Coarea.weighted_integral
#print axioms SparseHalfSuite.Coarea.difference_integral
#print axioms SparseHalfSuite.Coarea.edge_length
#print axioms SparseHalfSuite.Coarea.edge_inequality
