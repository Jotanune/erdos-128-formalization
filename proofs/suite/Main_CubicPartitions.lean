import Main_CubicTransform
import Inertia_ClosedLaw
open Finset Filter Topology R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Every part has the prescribed mass; the last budget is the sum over all parts. -/
def Parts (A : M I) (a : V I) (k : ℕ) (C : ℝ) : Prop :=
  ∃ g : Fin k→V I,(∀ s i,0≤g s i) ∧ (∀ i,(∑ s,g s i)=a i) ∧
    (∀ s,(∑ i,g s i)=1/(k:ℝ)) ∧ (∑ s,energy A (g s))≤C

theorem parts_quota {A : M I} {a : V I} {k : ℕ} (kp : 0<k) {C : ℝ} (parts : Parts A a k C) :
    QuotaBound A a (1/(k:ℝ)) (C/k) := by
  classical
  obtain ⟨g,nn,total,mass,cost⟩ := parts
  let c : ℝ := 1/k
  have pos : 0<(k:ℝ) := by exact_mod_cast kp
  have cp : 0≤c := by dsimp [c];positivity
  let π : V (Fin k) := fun _=>c
  have law : capacities π := ⟨fun _=>cp,by simp [π,c,pos.ne']⟩
  refine ⟨Fin k,inferInstance,π,g,⟨law,?_,?_⟩,?_⟩
  · intro s _;refine ⟨fun i=>⟨nn s i,?_⟩,mass s⟩
    exact (single_le_sum (fun z _=>nn z i) (mem_univ s)).trans_eq (total i)
  · intro i;change (∑ s,c*g s i)=_;rw [←mul_sum,total]
  · change (∑ s,c*energy A (g s))≤_;rw [←mul_sum]
    simpa [c,div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left cost cp

theorem parts_limit (A : M I) (w : V I) (v : ℕ→V I) (cap : ∀ n,capacities (v n))
    (limit : Tendsto v atTop (𝓝 w)) {k : ℕ} {C : ℝ} (h : ∀ n,Parts A (v n) k C) :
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
      (fun s _=>(energy_cont A).continuousAt.tendsto.comp (gv s))) tendsto_const_nhds
      (Eventually.of_forall fun n=>bills (σ n))
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.parts_quota
#print axioms SparseHalfSuite.CubicLaw.parts_limit
