import Main_PolicyPhysicalDegrees
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def sideCount (d : R2Replay.Data) (P : ℕ→Bool) :=
  let deg:=R2Replay.degrees d.graph
  (List.range deg.size).foldl (fun s i=>if P deg[i]! then s+d.graph.units[i]! else s) 0

theorem side_count (d : R2Replay.Data) (P : ℕ→Bool) :
    sideCount d P=∑ i : Fin d.graph.units.size,if P (R2Replay.degrees d.graph)[i.val]! then d.graph.units[i.val]! else 0 := by
  let f (i : ℕ):=if P (R2Replay.degrees d.graph)[i]! then d.graph.units[i]! else 0
  have item (t i : ℕ) : (if P (R2Replay.degrees d.graph)[i]! then t+d.graph.units[i]! else t)=t+f i := by
    cases how : P (R2Replay.degrees d.graph)[i]! <;> simp [how,f]
  have size : (R2Replay.degrees d.graph).size=d.graph.units.size := by simp [R2Replay.degrees]
  dsimp only [sideCount];rw [size];simp only [item,fold_add_edges,zero_add,range_nat_sum,←Fin.sum_univ_eq_sum_range];rfl

theorem side_mass (d : R2Replay.Data) (P : ℕ→Bool) (non : d.graph.units.toList.sum≠0)
    (bound : 2*sideCount d P≤d.graph.units.toList.sum) :
    (∑ i : Fin d.graph.units.size,if P (R2Replay.degrees d.graph)[i.val]! then vertexWeight d.graph i.val else 0)≤1/2 := by
  let N:ℝ:=d.graph.units.toList.sum
  have pos : 0<N := by dsimp [N];exact_mod_cast Nat.pos_of_ne_zero non
  have read (i : Fin d.graph.units.size) :
      (if P (R2Replay.degrees d.graph)[i.val]! then vertexWeight d.graph i.val else 0)=
        ((if P (R2Replay.degrees d.graph)[i.val]! then d.graph.units[i.val]! else 0:ℕ):ℝ)*N⁻¹ := by
    cases h : P (R2Replay.degrees d.graph)[i.val]! <;> simp [h,vertexWeight,N,div_eq_mul_inv]
  simp only [read,←sum_mul]
  rw [←Nat.cast_sum,←side_count,←div_eq_mul_inv]
  apply (div_le_iff₀ pos).mpr
  have h : 2*(sideCount d P:ℝ)≤N := by dsimp [N];exact_mod_cast bound
  linarith

theorem actual_median (d : R2Replay.Data) (ok : R2Replay.admissible d (R2Replay.degrees d.graph)=true) :
    let g:=d.graph
    let D:=row (fullAdj g) (fun j=>vertexWeight g j.val)
    let m:=(d.med:ℝ)/(g.units.toList.sum:ℝ)
    (∑ i : Fin g.units.size,if D i<m then vertexWeight g i.val else 0)≤1/2 ∧
    (∑ i : Fin g.units.size,if m<D i then vertexWeight g i.val else 0)≤1/2 := by
  intro g D m
  change (g.valid && 2*sideCount d (· < d.med)≤g.units.toList.sum && 2*sideCount d (· > d.med)≤g.units.toList.sum)=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have non:=(valid_full_graph g ok.1.1).1
  have pos : 0<(g.units.toList.sum:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero non
  have actual (i : Fin g.units.size) : D i=((R2Replay.degrees g)[i.val]!:ℝ)/g.units.toList.sum := actual_degree g i
  simp only [actual,m,div_lt_div_iff_of_pos_right pos,Nat.cast_lt]
  exact ⟨by simpa only [decide_eq_true_eq] using side_mass d (· < d.med) non ok.1.2,
         by simpa only [decide_eq_true_eq] using side_mass d (· > d.med) non ok.2⟩
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.side_count
#print axioms SparseHalfSuite.ReplayBounds.side_mass
#print axioms SparseHalfSuite.ReplayBounds.actual_median
