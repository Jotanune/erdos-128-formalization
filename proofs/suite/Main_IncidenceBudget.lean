import Main_ForestResidual
import Main_ForestMarkBias
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

def lowDeviation (r z : ℝ) := max 0 (r-z)
def highDeviation (r z : ℝ) := max 0 (z-r)
def incidenceCost (r z t : ℝ) := t*lowDeviation r z+(1-t)*highDeviation r z

theorem deviation_difference (r z : ℝ) : lowDeviation r z-highDeviation r z=r-z := by
  rcases le_total z r with h|h
  · simp [lowDeviation,highDeviation,max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
  · simp [lowDeviation,highDeviation,max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]

theorem common_deviation (ν d : V I) (law : capacities ν) :
    let r:=average ν d
    average ν (fun i=>lowDeviation r (d i))=average ν (fun i=>highDeviation r (d i)) := by
  intro r
  have eq : (fun i=>lowDeviation r (d i))-(fun i=>highDeviation r (d i))=(fun _=>r)-d := by
    funext i;exact deviation_difference _ _
  have bill:=congrArg (average ν) eq
  rw [map_sub,map_sub,avg_constant ν law] at bill
  exact sub_eq_zero.mp (bill.trans (sub_self r))

theorem incidence_account (ν d S : V I) (law : capacities ν) (rangeS : ∀ i,S i∈Set.Icc 0 1) :
    let r:=average ν d
    let D:=average ν (fun i=>highDeviation r (d i))
    let J:=r/2-average ν (fun i=>d i*S i)
    let m:=2*average ν S-1
    let G:=average ν (fun i=>incidenceCost r (d i) (S i))
    0≤G ∧ G≤2*D ∧ G=D+r*m/2+J ∧ r*m+2*J≤G := by
  intro r D J m G
  have eq:=common_deviation ν d law
  change average ν (fun i=>lowDeviation r (d i))=D at eq
  have lo (i : I) := le_max_left 0 (r-d i)
  have hi (i : I) := le_max_left 0 (d i-r)
  have pos i : 0 ≤ incidenceCost r (d i) (S i) := add_nonneg
    (mul_nonneg (rangeS i).1 (lo i)) (mul_nonneg (sub_nonneg.mpr (rangeS i).2) (hi i))
  have cap i : incidenceCost r (d i) (S i)≤lowDeviation r (d i)+highDeviation r (d i) := by
    unfold incidenceCost
    exact add_le_add (mul_le_of_le_one_left (lo i) (rangeS i).2)
      (mul_le_of_le_one_left (hi i) (by linarith only [(rangeS i).1]))
  have g0 : 0≤G:=sum_nonneg (fun i _=>mul_nonneg (law.1 i) (pos i))
  have upper:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (cap i) (law.1 i))
  simp only [mul_add,sum_add_distrib] at upper
  change G≤average ν (fun i=>lowDeviation r (d i))+D at upper;rw [eq] at upper
  have identity i : ν i*incidenceCost r (d i) (S i)=ν i*highDeviation r (d i)+r*(ν i*S i)-ν i*(d i*S i) := by
    unfold incidenceCost;nlinarith only [congrArg (fun z=>ν i*S i*z) (deviation_difference r (d i))]
  have value : G=D+r*average ν S-average ν (fun i=>d i*S i) := by
    change (∑ i,ν i*incidenceCost r (d i) (S i))=_
    simp only [identity,sum_sub_distrib,sum_add_distrib,←mul_sum];rfl
  have full : G=D+r*m/2+J := by dsimp only [m,J];linarith only [value]
  exact ⟨g0,by linarith only [upper],full,by linarith only [full,upper]⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.deviation_difference
#print axioms SparseHalfSuite.Cuts.common_deviation
#print axioms SparseHalfSuite.Cuts.incidence_account
