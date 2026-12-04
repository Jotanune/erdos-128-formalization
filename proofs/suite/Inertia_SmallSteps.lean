import Inertia_ExtremeLabels
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section

def ArbitrarilySmall (P : ℝ→Prop) : Prop := ∀ ε : ℝ,0<ε → ∃ t,0<t ∧ t<ε ∧ P t

theorem small_mono {P Q : ℝ→Prop} (p : ArbitrarilySmall P) (h : ∀ t,P t→Q t) : ArbitrarilySmall Q := by
  intro ε pos;obtain ⟨t,a,b,v⟩:=p ε pos;exact ⟨t,a,b,h t v⟩

theorem small_or {P Q : ℝ→Prop} (h : ArbitrarilySmall (fun t=>P t ∨ Q t)) :
    ArbitrarilySmall P ∨ ArbitrarilySmall Q := by
  classical
  by_contra! no
  obtain ⟨a,ap,absent⟩ : ∃ a : ℝ,0<a ∧ ∀ t,0<t → t<a → ¬P t := by
    have z:=no.1;simpa only [ArbitrarilySmall,not_forall,Classical.not_imp,not_exists,not_and,exists_prop] using z
  obtain ⟨b,bp,missing⟩ : ∃ b : ℝ,0<b ∧ ∀ t,0<t → t<b → ¬Q t := by
    have z:=no.2;simpa only [ArbitrarilySmall,not_forall,Classical.not_imp,not_exists,not_and,exists_prop] using z
  obtain ⟨t,pos,sm,choice⟩:=h (min a b) (lt_min ap bp)
  exact choice.elim (absent t pos (lt_of_lt_of_le sm (min_le_left _ _))) (missing t pos (lt_of_lt_of_le sm (min_le_right _ _)))

theorem finite_small_choice {L : Type} [Fintype L] (P : L→ℝ→Prop)
    (some : ArbitrarilySmall (fun t=>∃ l,P l t)) : ∃ l,ArbitrarilySmall (P l) := by
  classical
  have pick (s : Finset L) : ArbitrarilySmall (fun t=>∃ l∈s,P l t) → ∃ l,ArbitrarilySmall (P l) := by
    induction s using Finset.induction_on with
    | empty => intro h;obtain ⟨_,_,_,l,mem,_⟩:=h 1 one_pos;exact False.elim (notMem_empty l mem)
    | insert k s _ ih =>
      intro h
      have split:=small_mono h (Q:=fun t=>P k t ∨ ∃ l∈s,P l t) (by intro t ex;simpa only [exists_mem_insert] using ex)
      exact (small_or split).elim (fun ok=>⟨k,ok⟩) ih
  apply pick univ;exact small_mono some (by intro t h;simpa using h)

theorem small_quadratic_limit {a b c : ℝ} (h : ArbitrarilySmall (fun t=>a+t*b+t^2*c≤0)) : a≤0 := by
  by_contra! pos
  let den:=1+|b|+|c|
  have dp : 0<den:=by dsimp [den];positivity
  obtain ⟨t,tp,small,limit⟩:=h (min 1 (a/den)) (lt_min one_pos (div_pos pos dp))
  have one: t<1:=small.trans_le (min_le_left _ _)
  have size : t*den<a := (lt_div_iff₀ dp).mp (small.trans_le (min_le_right _ _))
  have lb := mul_le_mul_of_nonneg_left (neg_abs_le b) tp.le
  have lc := mul_le_mul_of_nonneg_left (neg_abs_le c) (sq_nonneg t)
  have cap:=mul_le_mul_of_nonneg_right (show t^2≤t by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr one.le)]) (abs_nonneg c)
  dsimp only [den] at size
  nlinarith only [lb,lc,cap,size,limit,tp]

theorem small_linear_limit {a b : ℝ} (h : ArbitrarilySmall (fun t=>a+t*b≤0)) : a≤0 := by
  apply small_quadratic_limit (b:=b) (c:=0);simpa using h

theorem small_slope_limit {b c : ℝ} (h : ArbitrarilySmall (fun t=>t*b+t^2*c≤0)) : b≤0 := by
  apply small_linear_limit (b:=c)
  intro ε pos;obtain ⟨t,positive,small,price⟩:=h ε pos
  exact ⟨t,positive,small,le_of_not_gt fun h'=>by nlinarith only [price,mul_pos positive h']⟩

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.small_mono
#print axioms SparseHalfSuite.Balance.small_or
#print axioms SparseHalfSuite.Balance.finite_small_choice
#print axioms SparseHalfSuite.Balance.small_quadratic_limit
#print axioms SparseHalfSuite.Balance.small_linear_limit
#print axioms SparseHalfSuite.Balance.small_slope_limit
