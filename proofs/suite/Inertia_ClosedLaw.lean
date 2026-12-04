import Inertia_SplitLaw
import R4_Density
open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- At fixed finite sample space and fixed probabilities the set of laws with
the specified cost budget is closed, including capacities which vanish. -/
theorem centered_limit (A : M I) (π : V Ω) (w : V I) (v : ℕ→V I)
    (cap : ∀ n,capacities (v n)) (limit : Tendsto v atTop (𝓝 w))
    (available : ∀ n,∃ f : Ω→V I,Centered A (v n) π f) :
    ∃ f : Ω→V I,Centered A w π f := by
  choose f proof using available
  let box := Set.Icc (0 : Ω→V I) (fun _ _=>1)
  have inside n : f n∈box := by
    refine ⟨fun z i=>((proof n).1 z).1 i |>.1,fun z i=>?_⟩
    have le := single_le_sum (s:=univ) (f:=v n) (fun j _=>(cap n).1 j) (mem_univ i)
    exact (((proof n).1 z).1 i).2.trans (le.trans_eq (cap n).2)
  obtain ⟨g,_,s,mono,converge⟩ := (show IsCompact box from isCompact_Icc).tendsto_subseq inside
  have gv z : Tendsto (fun n=>f (s n) z) atTop (𝓝 (g z)) := tendsto_pi_nhds.mp converge z
  have gi z i := tendsto_pi_nhds.mp (gv z) i
  have wi i := (tendsto_pi_nhds.mp limit i).comp mono.tendsto_atTop
  have avg {K : Type} [Fintype K] (q : V K) (F : ℕ→V K) (l : V K)
      (conv : ∀ k,Tendsto (fun n=>F n k) atTop (𝓝 (l k))) :
      Tendsto (fun n=>average q (F n)) atTop (𝓝 (average q l)) :=
    tendsto_finset_sum _ (fun k _=>tendsto_const_nhds.mul (conv k))
  have eq {a b : ℝ} {F H : ℕ→ℝ} (l : Tendsto F atTop (𝓝 a)) (r : Tendsto H atTop (𝓝 b))
      (same : ∀ n,F n=H n) : a=b := tendsto_nhds_unique l (by simpa only [funext same] using r)
  refine ⟨g,fun z=>⟨fun i=>⟨?_,?_⟩,?_⟩,fun i=>?_,?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (gi z i) (Eventually.of_forall fun n=>(((proof (s n)).1 z).1 i).1)
  · exact le_of_tendsto_of_tendsto (gi z i) (wi i) (Eventually.of_forall fun n=>(((proof (s n)).1 z).1 i).2)
  · exact eq (tendsto_finset_sum univ (fun i _=>gi z i)) tendsto_const_nhds (fun n=>((proof (s n)).1 z).2)
  · exact eq (avg π (fun n z=>f (s n) z i) (fun z=>g z i) (fun z=>gi z i))
      ((wi i).div_const 2) (fun n=>(proof (s n)).2.1 i)
  · exact le_of_tendsto_of_tendsto
      (avg π (fun n z=>energy A (f (s n) z)) (fun z=>energy A (g z)) (fun z=>(energy_cont A).continuousAt.tendsto.comp (gv z)))
      tendsto_const_nhds (Eventually.of_forall fun n=>(proof (s n)).2.2)
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.centered_limit

