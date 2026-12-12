import PetersenStability.Multi

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem relaxed (L : Finset Name) {s : Name → ℝ} (h : Inside s) (i : Name)
    (easy : ∀j,j∉L → j≠i→s j=0 ∨ s j=1) :
    6+2*min (s i) (1-s i) ≤ mixed s := by
  induction L using Finset.induction_on generalizing s with
  | empty => exact corner h i fun j=>easy j (notMem_empty _)
  | @insert j L hj ih =>
    by_cases e:j=i
    · exact ih h fun a ha ne=>easy a (by simp [e,ha,ne]) ne
    have test (u : ℝ) (hu : u=0 ∨ u=1) :
        6+2*min (s i) (1-s i) ≤ mixed (update s j u) := by
      have inside : Inside (update s j u) := by
        intro a
        by_cases f:a=j
        · rcases hu with rfl|rfl <;> simp [update,f]
        simpa [update,f] using h a
      have hh := ih inside
      rw [show update s j u i=s i by simp [update,Ne.symm e]] at hh
      refine hh ?_
      intro a ha ne
      by_cases f:a=j
      · simpa [update,f] using hu
      simpa [update,f] using easy a (by simp [f,ha]) ne
    rw [cube s j]
    linarith only [mul_le_mul_of_nonneg_left (test 0 (Or.inl rfl)) (sub_nonneg.mpr (h j).2),
      mul_le_mul_of_nonneg_left (test 1 (Or.inr rfl)) (h j).1]

def majority (s : Name → ℝ) (a : Name) : Bool := decide (1/2≤ s a)

theorem minority {s : Name → ℝ} (h : Inside s) (cheap : mixed s<6+1/250) (i : Name) :
    |s i-unit (majority s i)|≤1/500 := by
  have K:=relaxed univ h i (fun j hj=>(hj (mem_univ j)).elim)
  by_cases e:1/2≤ s i
  · rw [min_eq_right (by linarith only [e] : 1-s i≤ s i)] at K
    rw [show unit (majority s i)=1 by rw [majority,decide_eq_true e];rfl,
      abs_of_nonpos (sub_nonpos.mpr (h i).2)]
    linarith only [K,cheap]
  rw [min_eq_left (by linarith only [not_le.mp e] : s i≤1-s i)] at K
  rw [show unit (majority s i)=0 by rw [majority,decide_eq_false e];rfl,sub_zero,
    abs_of_nonneg (h i).1]
  linarith only [K,cheap]

theorem mono_nn {a b : ℝ} (ha : 0≤a ∧ a≤1) (hb : 0≤ b ∧ b≤1) :
    0≤mono a b :=
  add_nonneg (mul_nonneg ha.1 hb.1) (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))

theorem pure_near {s : Name → ℝ} (h : Inside s) (cheap : mixed s<6+1/250)
    (i j : Name) :
    mono (unit (majority s i)) (unit (majority s j)) ≤ mono (s i) (s j)+1/200 := by
  have A:=minority h cheap i
  have B:=minority h cheap j
  have C:=mono_nn (h i) (h j)
  cases q:majority s i <;> cases r:majority s j
  · simp only [q,r,unit,Bool.false_eq_true,if_false,sub_zero,abs_of_nonneg (h i).1,
      abs_of_nonneg (h j).1] at A B
    norm_num [mono,unit]
    linarith only [A,B,mul_nonneg (h i).1 (h j).1]
  · simp [unit,mono]
    unfold mono at C
    linarith only [C]
  · simp [unit,mono]
    unfold mono at C
    linarith only [C]
  rw [q,show unit true=1 from rfl,abs_of_nonpos (sub_nonpos.mpr (h i).2)] at A
  rw [r,show unit true=1 from rfl,abs_of_nonpos (sub_nonpos.mpr (h j).2)] at B
  norm_num [mono,unit]
  linarith only [A,B,mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr (h j).2)]

theorem majority_star {s : Name → ℝ} (h : Inside s) (cheap : mixed s<6+1/250) :
    Star (majority s) := by
  have H (i : Name) : (∑j∈N i,mono (unit (majority s i)) (unit (majority s j)))≤
      (∑j∈N i,mono (s i) (s j))+3/200 := by
    have E:=sum_le_sum (s:=N i) (fun j _=>pure_near h cheap i j)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,neighbours.1] at E
    linarith only [E]
  have E := sum_le_sum (s:=univ) (fun i _=>H i)
  rw [sum_add_distrib,ten_total] at E
  change mixed (unit ∘ majority s)≤mixed s+10*(3/200) at E
  rw [exact_cost] at E
  apply minimum_star
  have L : (countMono (majority s):ℝ)<8:=by linarith only [E,cheap]
  exact_mod_cast L


end
end L128.PetersenStability
#print axioms L128.PetersenStability.relaxed
#print axioms L128.PetersenStability.minority
#print axioms L128.PetersenStability.majority_star

