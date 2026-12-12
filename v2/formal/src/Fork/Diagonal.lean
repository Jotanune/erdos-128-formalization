import Fork.Tensor

/- A branch cost can be majorized by an integer Gram decomposition
plus a symmetric diagonally dominant remainder. An identically zero
remainder is supported by a simpler check. -/
namespace L128.Bound23.Price.Fork
open Host
set_option maxHeartbeats 1500000

def dominates (n : ℕ) (Q : Grid) : Bool :=
  each n fun i => each n (fun j => Q i j == Q j i) &&
    decide (totalInt (fun j => |Q i j|) n ≤ 2*Q i i)

variable {n : ℕ} {Q : Grid}

theorem dominates_real (h : dominates n Q = true) :
    (∀ i<n, ∀ j<n,Q i j=Q j i) ∧
    ∀ i<n, (∑ j ∈ Finset.range n, |(Q i j:ℝ)|) ≤ 2*(Q i i:ℝ) := by
  simp only [dominates,each_iff,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨fun i hi => (h i hi).1,fun i hi => ?_⟩
  have he : (totalInt (fun j => |Q i j|) n:ℝ) ≤ 2*(Q i i:ℝ) := by exact_mod_cast (h i hi).2
  simpa only [total_cast,Int.cast_abs] using he

theorem single_term (i j : ℕ) (v : ℝ) (f : Vec) :
    (if j=i then 4*v*(f i)^2 else 0) ≤
      2*(f i*f j*v)+|v| * (f i)^2+|v| * (f j)^2 := by
  by_cases h : j=i
  · subst j
    rw [if_pos rfl]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self v) (sq_nonneg (f i))]
  rw [if_neg h]
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv]
    linarith only [mul_nonneg hv (sq_nonneg (f i+f j))]
  · rw [abs_of_nonpos hv]
    linarith only [mul_nonneg (neg_nonneg.mpr hv) (sq_nonneg (f i-f j))]

theorem dominates_sound (h : dominates n Q = true) (f : Vec) : 0 ≤ form n f Q := by
  obtain ⟨hs,hd⟩ := dominates_real h
  let R := Finset.range n
  let F (i j : ℕ) := |(Q i j:ℝ)| * (f i)^2
  have swap : (∑ i ∈ R,∑ j ∈ R, |(Q i j:ℝ)| * (f j)^2) = ∑ i ∈ R,∑ j ∈ R,F i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => by
      rw [hs i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
  have cost : (∑ i ∈ R,∑ j ∈ R, F i j) ≤ ∑ i ∈ R,2*(Q i i:ℝ)*(f i)^2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    dsimp only [F]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.mp hi)) (sq_nonneg _)
  have he : (∑ i ∈ R,4*(Q i i:ℝ)*(f i)^2) ≤ ∑ i ∈ R,∑ j ∈ R,
      (2*(f i*f j*(Q i j:ℝ))+F i j+|(Q i j:ℝ)| * (f j)^2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have ht := Finset.sum_le_sum (s:=R) fun j _ => single_term i j (Q i j:ℝ) f
    simpa only [Finset.sum_ite_eq',if_pos hi] using ht
  simp only [Finset.sum_add_distrib,swap,← Finset.mul_sum] at he
  have hx : (∑ i ∈ R,4*(Q i i:ℝ)*(f i)^2) = 2*∑ i ∈ R,2*(Q i i:ℝ)*(f i)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ ∑ i ∈ R,∑ j ∈ R, f i*f j*(Q i j:ℝ)
  linarith only [he,cost,hx]

structure Factor where
  scale : ℕ
  col : Row

def Factor.square (a : Factor) : Outer := ⟨a.scale,a.col,a.col⟩

theorem Factor.nonnegative (n : ℕ) (f : Vec) (xs : List Factor) :
    0 ≤ price n f (xs.map Factor.square) := by
  induction xs with
  | nil => simp [price]
  | cons x xs ih =>
    rw [List.map_cons,price,List.map_cons,List.sum_cons]
    refine add_nonneg ?_ ih
    simp only [Outer.evalAt,square,Int.cast_natCast,mul_assoc,← sq]
    positivity

structure Majorant where
  scale : ℕ
  factors : List Factor
  full : Bool

def Majorant.gap (h : Majorant) (A : Grid) (xs : List Outer) : Grid :=
  fun i j => (h.scale:ℤ)*A i j - material (xs++h.factors.map Factor.square) i j

def Majorant.test (h : Majorant) (n : ℕ) (A : Grid) (xs : List Outer) : Bool :=
  decide (0 < h.scale) && if h.full then dominates n (atM (build n n (h.gap A xs)))
    else each n fun i => each n fun j => h.gap A xs i j == 0

theorem Majorant.sound {d : Majorant} {A : Grid} {xs : List Outer} {f : Vec}
    (ht : d.test n A xs=true) (hp : 0 ≤ price n f xs) : 0 ≤ form n f A := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hd,h⟩ := ht
  have hg : 0 ≤ form n f (d.gap A xs) := by
    split_ifs at h
    · have hq := dominates_sound h f
      exact hq.trans_eq (form_congr fun i hi j hj => at_build _ hi hj)
    · simp only [each_iff,beq_iff_eq] at h
      rw [form_congr (R:=fun _ _ => 0) h]
      simp [form]
  unfold gap at hg
  rw [form_sub,form_scale,form_price,price_append,Int.cast_natCast] at hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d.scale by exact_mod_cast hd)
  linarith only [hg,hp,Factor.nonnegative n f d.factors]

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Majorant.sound
