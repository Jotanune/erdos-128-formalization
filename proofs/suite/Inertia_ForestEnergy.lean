import Inertia_ForestHalves
import Rigidity_RotationLoss
open Finset R3Spectral
namespace SparseHalfSuite.PentagonForest
open PivotCensus Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def fiberKernel (u v : I×Fin 5) : ℝ := if u.1=v.1 then modelKernel u.2 v.2 else 0
def wire (R : Rooting I) (m : I→Fin 5→Fin 32) (u v : I×Fin 5) : ℝ :=
  if R.parent v.1=u.1 ∧ R.parent v.1≠v.1 then (entry (m v.1) u.2 v.2:ℝ) else 0
def combined (R : Rooting I) (m : I→Fin 5→Fin 32) (u v : I×Fin 5) :=
  fiberKernel u v+wire R m u v+wire R m v u

def matrixBlock (K : M (I×Fin 5)) (f : V (I×Fin 5)) (a b : I) := ∑ s,∑ t,f (a,s)*K (a,s) (b,t)*f (b,t)

omit [DecidableEq I] in
theorem block_sum (K : M (I×Fin 5)) (f : V (I×Fin 5)) :
    2*energy K f=∑ a,∑ b,matrixBlock K f a b := by
  rw [energy_pairs]
  simp only [Fintype.sum_prod_type,matrixBlock]
  apply sum_congr rfl;intro a _;rw [sum_comm]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro s _
  apply sum_congr rfl;intro t _;ring

theorem internal_energy (f : V (I×Fin 5)) : energy fiberKernel f=∑ i,energy modelKernel (fun s=>f (i,s)) := by
  have pair a b : matrixBlock fiberKernel f a b=(if a=b then 2*energy modelKernel (fun t=>f (a,t)) else 0) := by
    by_cases h : a=b
    · subst b;rw [if_pos rfl,energy_pairs];unfold matrixBlock
      apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _;simp [fiberKernel];ring
    · simp [matrixBlock,fiberKernel,h]
  have z := block_sum fiberKernel f
  simp only [pair,sum_ite_eq,mem_univ,ite_true,←mul_sum] at z
  linarith only [z]

theorem wire_form (R : Rooting I) (m : I→Fin 5→Fin 32) (f : V (I×Fin 5)) :
    form (wire R m) f f=∑ j,if R.parent j=j then 0 else
      crossing (m j) (fun s=>f (R.parent j,s)) (fun t=>f (j,t)) := by
  have pair a b : matrixBlock (wire R m) f a b=if R.parent b=a ∧ R.parent b≠b then
      crossing (m b) (fun s=>f (a,s)) (fun t=>f (b,t)) else 0 := by
    by_cases h : R.parent b=a ∧ R.parent b≠b <;> simp [matrixBlock,wire,crossing,h]
  have z := block_sum (wire R m) f
  change 2*(form (wire R m) f f/2)=_ at z;rw [show 2*(form (wire R m) f f/2)=form (wire R m) f f by ring] at z
  rw [z,sum_comm]
  apply sum_congr rfl;intro b _
  by_cases root : R.parent b=b <;> simp [pair,root]

theorem forest_energy (R : Rooting I) (m : I→Fin 5→Fin 32) (f : V (I×Fin 5)) :
    energy (combined R m) f=(∑ i,energy modelKernel (fun s=>f (i,s)))+
      ∑ j,if R.parent j=j then 0 else crossing (m j) (fun s=>f (R.parent j,s)) (fun t=>f (j,t)) := by
  rw [←internal_energy,←wire_form]
  let g (K : M (I×Fin 5)) := ∑ u,∑ v,f u*f v*K u v
  have full : g (combined R m)=g fiberKernel+g (wire R m)+g (wire R m) := by
    let W := wire R m
    have swap : (∑ u,∑ v,f u*f v*W v u)=g W := by
      rw [sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;ring
    simpa only [g,combined,mul_add,sum_add_distrib] using
      congrArg (fun z=>g fiberKernel+g W+z) swap
  have f1 := energy_pairs (combined R m) f
  have f2 := energy_pairs fiberKernel f
  have f3 := energy_pairs (wire R m) f
  change 2*(form (wire R m) f f/2)=g (wire R m) at f3
  change 2*energy (combined R m) f=g _ at f1
  change 2*energy fiberKernel f=g _ at f2
  linarith only [full,f1,f2,f3]

omit [DecidableEq I] in
theorem forest_capacity (p : I→ℝ) (hp : capacities p) :
    capacities (fun z : I×Fin 5=>p z.1/5) := by
  refine ⟨fun z=>div_nonneg (hp.1 _) (by norm_num),?_⟩
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have localMass i : (5:ℝ)*(p i/5)=p i := by ring
  simpa only [Nat.cast_ofNat,localMass] using hp.2
end
end SparseHalfSuite.PentagonForest
#print axioms SparseHalfSuite.PentagonForest.block_sum
#print axioms SparseHalfSuite.PentagonForest.internal_energy
#print axioms SparseHalfSuite.PentagonForest.wire_form
#print axioms SparseHalfSuite.PentagonForest.forest_energy
#print axioms SparseHalfSuite.PentagonForest.forest_capacity
