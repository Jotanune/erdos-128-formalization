import Inertia_CycleTheorem
import Inertia_ClosedLaw
open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.PentagonGluing
open PentagonForest Cuts
noncomputable section

/-- At every length at least five the original triangle-free graph on pentagon
pieces admits a centered law, also when a piece has mass zero. -/
theorem pentagon_cycles {n : ℕ} [NeZero n] (size : 5≤n) (p : V (Fin n)) (hp : capacities p)
    (E : (Fin n×Fin 5)→(Fin n×Fin 5)→Bool) (cy : CycleGraph E) : CycleLaw p E := by
  obtain ⟨d,pos,lim⟩ := R4Sphere.positiveRationalDensity p hp
  let q (j : ℕ) (i : Fin n) := (d j i:ℝ)/(∑ k,(d j k:ℝ))
  have den j : 0<∑ k,(d j k:ℝ) := lt_of_lt_of_le (by change 0<(d j (0:Fin n):ℝ);exact_mod_cast pos j (0:Fin n))
    (single_le_sum (s:=univ) (f:=fun i=>(d j i:ℝ)) (fun _ _=>Nat.cast_nonneg _) (mem_univ (0 : Fin n)))
  have qp j i : 0<q j i := div_pos (by exact_mod_cast pos j i) (den j)
  have qc j : capacities (q j) := by
    refine ⟨fun i=>(qp j i).le,?_⟩;simp only [q,div_eq_mul_inv,←sum_mul,mul_inv_cancel₀ (den j).ne']
  have laws (j : ℕ) : CycleLaw (q j) E := by
    rcases size.eq_or_lt with h|h
    · subst n;exact pentagon_cycle_law _ (qc j) (qp j) E cy
    · exact long_cycle_law (by omega) _ (qc j) (qp j) E cy
  have converge : Tendsto (fun j (i : Fin n×Fin 5)=>q j i.1/5) atTop (𝓝 (fun i=>p i.1/5)) :=
    tendsto_pi_nhds.mpr fun i=>(tendsto_pi_nhds.mp lim i.1).div_const _
  obtain ⟨f,law⟩ := centered_limit (binaryGraph E) (productLaw uniformTen uniformTen) _ _
    (fun j=>forest_capacity _ (qc j)) converge (fun j=>by obtain ⟨f,law,_⟩ := laws j;exact ⟨f,law⟩)
  exact ⟨f,law,law_implies_beta _ _ _ _ (forest_capacity p hp) (product_probability ten_law ten_law) law⟩
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.pentagon_cycles

