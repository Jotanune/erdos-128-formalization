import Main_PolicyCorrectedMatrix
import Main_PolicyLowerEnergy
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem range_nat_sum (f : ℕ→ℕ) (n : ℕ) : ((List.range n).map f).sum=∑ i∈range n,f i := by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,ih,sum_range_succ]

theorem units_degree (g : Graph) (i : Fin g.units.size) :
    (R2Replay.degrees g)[i.val]! = ∑ j : Fin g.units.size,if g.adj i.val j.val then g.units[j.val]! else 0 := by
  let f (j : ℕ):=if g.adj i.val j then g.units[j]! else 0
  have item (t j : ℕ) : (if g.adj i.val j then t+g.units[j]! else t)=t+f j := by cases h : g.adj i.val j <;> simp [h,f]
  have entry : (R2Replay.degrees g)[i.val]! = (List.range g.units.size).foldl (fun t j=>if g.adj i.val j then t+g.units[j]! else t) 0 := by simp [R2Replay.degrees,i.isLt]
  rw [entry];simp only [item,fold_add_edges,zero_add,range_nat_sum,←Fin.sum_univ_eq_sum_range];rfl

theorem actual_degree (g : Graph) (i : Fin g.units.size) :
    row (fullAdj g) (fun j=>vertexWeight g j.val) i=((R2Replay.degrees g)[i.val]!:ℝ)/(g.units.toList.sum:ℝ) := by
  unfold row;rw [units_degree,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl;intro j _
  unfold fullAdj vertexWeight;cases g.adj i.val j.val <;> simp [div_eq_mul_inv]

theorem integer_spread (d : R2Replay.Data) :
    R2Replay.spread d (R2Replay.degrees d.graph) =
      ∑ i : Fin d.graph.units.size,d.graph.units[i.val]!*(max (R2Replay.degrees d.graph)[i.val]! d.med-min (R2Replay.degrees d.graph)[i.val]! d.med) := by
  have size : (R2Replay.degrees d.graph).size=d.graph.units.size := by simp [R2Replay.degrees]
  unfold R2Replay.spread
  rw [fold_add_edges,zero_add,range_nat_sum,size,←Fin.sum_univ_eq_sum_range]

theorem physical_spread (d : R2Replay.Data) :
    let g:=d.graph
    let N:ℝ:=g.units.toList.sum
    let D:=row (fullAdj g) (fun j=>vertexWeight g j.val)
    (R2Replay.spread d (R2Replay.degrees g):ℝ)/N^2=
      ∑ i : Fin g.units.size,vertexWeight g i.val*|D i-(d.med:ℝ)/N| := by
  intro g N D
  rw [integer_spread,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl;intro i _
  let a:ℕ:=(R2Replay.degrees g)[i.val]!
  have dif : ((max a d.med-min a d.med:ℕ):ℝ)=|(a:ℝ)-d.med| := by
    rcases le_total a d.med with h|h
    · simp [max_eq_right h,min_eq_left h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h) : (a:ℝ)-d.med≤0)]
    · simp [max_eq_left h,min_eq_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h) : 0≤(a:ℝ)-d.med)]
  have np : 0≤N := Nat.cast_nonneg _
  change ((d.graph.units[i.val]!* (max a d.med-min a d.med):ℕ):ℝ)/N^2=vertexWeight g i.val*|D i-(d.med:ℝ)/N|
  rw [show D i=(a:ℝ)/N from actual_degree g i,Nat.cast_mul,dif,←sub_div,abs_div,abs_of_nonneg np]
  unfold vertexWeight;change _=(g.units[i.val]!:ℝ)/N*(|(a:ℝ)-d.med|/N);ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.range_nat_sum
#print axioms SparseHalfSuite.ReplayBounds.units_degree
#print axioms SparseHalfSuite.ReplayBounds.actual_degree
#print axioms SparseHalfSuite.ReplayBounds.integer_spread
#print axioms SparseHalfSuite.ReplayBounds.physical_spread
