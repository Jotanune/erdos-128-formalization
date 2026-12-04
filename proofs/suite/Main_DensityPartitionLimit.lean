import Main_CubicPartitions

open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section

variable {I : Type} [Fintype I]

/-- Joint finite allocations persist when both the capacities and the total
within-part energy budgets vary. The limit is a single simultaneous partition. -/
theorem parts_limit_with_budgets (A : M I) (w : V I) (v : ℕ→V I) (cap : ∀ n,capacities (v n))
    (limit : Tendsto v atTop (𝓝 w)) {k : ℕ} {C : ℝ} (d : ℕ → ℝ) (cost_limit : Tendsto d atTop (𝓝 C))
    (h : ∀ n,Parts A (v n) k (d n)) :
    Parts A w k C := by
  classical
  choose f nn totals mass bills using h
  let box := Set.Icc (0 : Fin k→V I) (fun _ _=>1)
  have inside n : f n∈box := by
    refine ⟨nn n,fun s i=>?_⟩
    have one := (single_le_sum (s:=univ) (f:=v n) (fun j _=>(cap n).1 j) (mem_univ i)).trans_eq (cap n).2
    exact ((single_le_sum (fun z _=>nn n z i) (mem_univ s)).trans_eq (totals n i)).trans one
  obtain ⟨g,gb,σ,mono,converge⟩ := (show IsCompact box from isCompact_Icc).tendsto_subseq inside
  have gv s : Tendsto (fun n=>f (σ n) s) atTop (𝓝 (g s)) := tendsto_pi_nhds.mp converge s
  have gi s i := tendsto_pi_nhds.mp (gv s) i
  have wi i := (tendsto_pi_nhds.mp limit i).comp mono.tendsto_atTop
  refine ⟨g,gb.1,?_,?_,?_⟩
  · intro i
    have left := tendsto_finset_sum univ (fun s _=>gi s i)
    exact tendsto_nhds_unique left (by simpa only [totals] using wi i)
  · intro s
    have left := tendsto_finset_sum univ (fun i _=>gi s i)
    exact tendsto_nhds_unique left (by simpa only [mass] using (tendsto_const_nhds (x:=(1:ℝ)/(k:ℝ)) (f:=atTop (α:=ℕ))))
  · exact le_of_tendsto_of_tendsto (tendsto_finset_sum univ
      (fun s _=>(energy_cont A).continuousAt.tendsto.comp (gv s))) (cost_limit.comp mono.tendsto_atTop)
      (Eventually.of_forall fun n=>bills (σ n))
end
end SparseHalfSuite.CubicLaw

#print axioms SparseHalfSuite.CubicLaw.parts_limit_with_budgets
