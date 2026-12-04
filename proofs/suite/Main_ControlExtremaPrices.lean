import HalfExtremes
open Finset R3Spectral
namespace SparseHalfSuite.ControlExtrema
variable {I : Type}

/-- Total of a vector on the given ordered sites. -/
def total (f : I→ℝ) (l : List I) := (l.map f).sum
def linear (p f : I→ℝ) (l : List I) := total (fun i=>p i*f i) l
def pairs (a : I→I→ℕ) (f : I→ℝ) : List I→ℝ
  | []=>0
  | i::l=>f i*linear (fun j=>(a i j:ℝ)) f l+pairs a f l

@[simp] theorem total_nil (f : I→ℝ) : total f []=0 := rfl
@[simp] theorem total_cons (f : I→ℝ) (i : I) (l : List I) :
    total f (i::l)=f i+total f l := rfl
@[simp] theorem linear_nil (p f : I→ℝ) : linear p f []=0 := rfl
@[simp] theorem linear_cons (p f : I→ℝ) (i : I) (l : List I) :
    linear p f (i::l)=p i*f i+linear p f l := rfl

theorem linear_add (p t f : I→ℝ) (l : List I) :
    linear (fun i=>p i+t i) f l=linear p f l+linear t f l := by
  induction l with | nil=>simp | cons i l ih=>simp only [linear_cons,ih];ring

theorem linear_scale (k : ℝ) (p f : I→ℝ) (l : List I) :
    linear (fun i=>k*p i) f l=k*linear p f l := by
  induction l with | nil=>simp | cons i l ih=>simp only [linear_cons,ih];ring

theorem linear_pos (p f : I→ℝ) (hp : ∀ i,0≤p i) (hf : ∀ i,0≤f i) (l : List I) :
    0≤linear p f l := by
  induction l with
  | nil=>simp
  | cons i l ih=>exact add_nonneg (mul_nonneg (hp i) (hf i)) ih

theorem pairs_pos (a : I→I→ℕ) (f : I→ℝ) (hf : ∀ i,0≤f i) (l : List I) :
    0≤pairs a f l := by
  induction l with
  | nil=>exact le_rfl
  | cons i l ih=>exact add_nonneg (mul_nonneg (hf i) (linear_pos _ _ (by intro j;positivity) hf l)) ih

/-- Symmetry identifies the unordered list energy with half the full quadratic sum. -/
theorem symmetric_sum (a : I→I→ℕ) (sy : ∀ i j,a i j=a j i) (di : ∀ i,a i i=0)
    (f : I→ℝ) (l : List I) :
    linear (fun i=>linear (fun j=>(a i j:ℝ)) f l) f l=2*pairs a f l := by
  induction l with
  | nil=>simp [pairs]
  | cons i l ih=>
    simp only [linear_cons,di,Nat.cast_zero,zero_mul,zero_add,pairs]
    rw [linear_add]
    have same : (fun j=>(a j i:ℝ)*f i)=(fun j=>f i*(a i j:ℝ)) := by
      funext j;rw [sy j i,mul_comm]
    rw [same,linear_scale,ih]
    ring

def capSum (c : I→ℕ) (l : List I) := (l.map c).sum
def discount (c p : I→ℕ) (k : ℕ) (l : List I) := (l.map fun i=>(k-p i)*c i).sum

theorem within_capacity (c : I→ℕ) (f : I→ℝ) (h : ∀ i,f i≤c i) (l : List I) :
    total f l≤(capSum c l:ℝ) := by
  induction l with
  | nil=>simp [capSum]
  | cons i l ih=>
    change f i+total f l≤((c i+capSum c l:ℕ):ℝ)
    push_cast;exact add_le_add (h i) ih

theorem purchase (c p : I→ℕ) (f : I→ℝ) (box : ∀ i,0≤f i∧f i≤c i) (k : ℕ) (l : List I) :
    (k:ℝ)*total f l≤linear (fun i=>(p i:ℝ)) f l+(discount c p k l:ℝ) := by
  induction l with
  | nil=>simp [discount]
  | cons i l ih=>
    have h : (k:ℝ)*f i≤(p i:ℝ)*f i+((k-p i:ℕ):ℝ)*(c i:ℝ) := by
      by_cases le:p i≤k
      · rw [Nat.cast_sub le]
        have dk : (0:ℝ)≤(k:ℝ)-p i := sub_nonneg.mpr (by exact_mod_cast le)
        nlinarith only [mul_nonneg dk (sub_nonneg.mpr (box i).2)]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le),Nat.cast_zero,zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_ge le : k≤p i)) (box i).1
    change (k:ℝ)*(f i+total f l)≤(p i:ℝ)*f i+linear _ f l+(((k-p i)*c i+discount c p k l:ℕ):ℝ)
    push_cast
    linarith only [h,ih]
end SparseHalfSuite.ControlExtrema
#print axioms SparseHalfSuite.ControlExtrema.symmetric_sum
#print axioms SparseHalfSuite.ControlExtrema.purchase
#print axioms SparseHalfSuite.ControlExtrema.linear_add
#print axioms SparseHalfSuite.ControlExtrema.linear_cons
#print axioms SparseHalfSuite.ControlExtrema.linear_nil
#print axioms SparseHalfSuite.ControlExtrema.linear_pos
#print axioms SparseHalfSuite.ControlExtrema.linear_scale
#print axioms SparseHalfSuite.ControlExtrema.pairs_pos
#print axioms SparseHalfSuite.ControlExtrema.total_cons
#print axioms SparseHalfSuite.ControlExtrema.total_nil
#print axioms SparseHalfSuite.ControlExtrema.within_capacity
