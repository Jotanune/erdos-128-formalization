import Main_ColoredCollectionProgram
import Main_ColoredFlagContraction
open Finset
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

theorem range_sum (f:Nat→Int) (n:Nat):
    ((List.range n).map f).sum=∑ r∈Finset.range n,f r:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp

/-- Extending each stored lower row by zeros gives exactly the integer Gram
matrix of the original lower triangular factor. -/
theorem gram_exact (v:Weights) {n:Nat} (i j:Fin n):
    gramNumerator v i j=integerGram (fun s t:Fin n=>lower v s t) i j:=by
  unfold gramNumerator integerGram
  rw [range_sum]
  change _ = ∑ t : Fin n,(fun r : Nat=>lower v i r*lower v j r) t.val
  rw [Fin.sum_univ_eq_sum_range (fun r : Nat=>lower v i r*lower v j r) n]
  apply Finset.sum_subset (Finset.range_mono (by have hi:=i.isLt;have hj:=j.isLt;omega))
  intro t _ outside
  simp only [Finset.mem_range] at outside
  by_cases le : t ≤ i.val
  · have no : ¬ t ≤ j.val:=by omega
    simp [lower,no]
  · simp [lower,le]

theorem normalized_gram (v:Weights) {n:Nat} (i j:Fin n) (S d:Int):
    ((if i=j then gramNumerator v i j else 2*gramNumerator v i j:Int):ℝ)/((d:ℝ)*S*S)=
    (if i=j then (integerGram (fun s t:Fin n=>lower v s t) i j:ℝ)
     else 2*(integerGram (fun s t:Fin n=>lower v s t) i j:ℝ))/((d:ℝ)*S^2):=by
  rw [gram_exact v i j]
  by_cases eq:i=j <;> simp only [eq,if_true,if_false,Int.cast_mul,Int.cast_ofNat,pow_two,mul_assoc]

end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.range_sum
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.gram_exact
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.normalized_gram
