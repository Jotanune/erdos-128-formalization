import Main_RegionalOddWalk
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open FiniteRows Minimum PathStructure DegreeReduction CycleIndex
noncomputable section
variable {I : Type} [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

omit [DecidableEq I] in theorem trace_count {n : ℕ} (X : Finset I) (w : V I) (q : Fin n→I) :
    (∑ i,value w (traceRow E X (q i))) =
      ∑ v∈X,w v*((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ) := by
  unfold value traceRow;simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl;intro v _
  calc
    _ = ∑ i : Fin n,w v*(if E (q i) v then 1 else 0) := by
      apply sum_congr rfl;intro i _;by_cases e : E (q i) v <;> simp [e]
    _ = _ := by rw [←mul_sum];simp

omit [DecidableEq I] in theorem independence_count {n : ℕ} [NeZero n] (odd : Odd n)
    (q : Fin n→I) (steps : ∀ i,E (q i) (q (i+1))) (sy : Symmetric E) (tf : TriangleFree E) (v : I) :
    2*(univ.filter (fun i : Fin n=>E (q i) v)).card≤n-1 := by
  let bit (i : Fin n) : ℕ := if E (q i) v then 1 else 0
  have point (i : Fin n) : bit i+bit (i+1)≤1 := by
    by_cases a : E (q i) v <;> by_cases b : E (q (i+1)) v
    · exact (tf (q i) (q (i+1)) v (steps i) b (sy a)).elim
    all_goals simp [bit,a,b]
  have sum := sum_le_sum (s:=univ) (fun i _=>point i)
  have shift : (∑ i,bit (i+1))=∑ i,bit i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) bit
  rw [sum_add_distrib,shift] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at sum
  have count : (∑ i,bit i)=(univ.filter (fun i : Fin n=>E (q i) v)).card := by simp [bit]
  rw [count] at sum
  have twice : 2*(univ.filter (fun i : Fin n=>E (q i) v)).card≤n := by simpa [two_mul] using sum
  obtain ⟨t,nt⟩ := odd
  omega

omit [DecidableEq I] in theorem short_excluded {n : ℕ} [NeZero n] (odd : Odd n) (sy : Symmetric E) (tf : TriangleFree E)
    (X : Finset I) {w : V I} (nn : ∀ i,0≤w i) (q : Fin n→I) (steps : ∀ i,E (q i) (q (i+1)))
    (high : ∀ i,8*value w X/17<value w (traceRow E X (q i))) : 17<n := by
  by_contra! short
  have pos : 0<n := Nat.pos_of_ne_zero (NeZero.ne _)
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have bound (v : I) := independence_count odd q steps sy tf v
  have twice v : 2*((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ)≤(n:ℝ)-1 := by
    have := bound v
    have h : 2*(univ.filter (fun i : Fin n=>E (q i) v)).card+1≤n := by omega
    have realBound : 2*((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ)+1≤(n:ℝ) := by exact_mod_cast h
    linarith only [realBound]
  have sum := sum_le_sum (s:=X) fun v _=>mul_le_mul_of_nonneg_left (twice v) (nn v)
  have lower := sum_lt_sum_of_nonempty univ_nonempty (fun i _=>high i)
  rw [trace_count] at lower
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  have left (v : I) : w v*(2*((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ))=
      2*(w v*((univ.filter (fun i : Fin n=>E (q i) v)).card:ℝ)) := by ring
  simp only [left,←mul_sum,←sum_mul] at sum
  have x0 : 0≤value w X := sum_nonneg fun i _=>nn i
  have factor := mul_nonneg x0 (show 0≤17-(n:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast short))
  change _≤value w X*((n:ℝ)-1) at sum
  nlinarith only [sum,lower,factor]

end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.trace_count
#print axioms SparseHalfSuite.TraceCut.independence_count
#print axioms SparseHalfSuite.TraceCut.short_excluded

