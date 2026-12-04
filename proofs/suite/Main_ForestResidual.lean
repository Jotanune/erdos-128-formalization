import Main_ForestDefect
import Main_InsideResidual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The residual is the true uncovered edge energy after choosing a small-shore vertex. -/
theorem uncovered_energy (A : M I) (tf : R4Sphere.TF A) (ν : V I) (i : I) :
    energy A (fun j=>ν j-neighborMass A ν i j)=residual A ν (row A ν) (average ν (row A ν)) i := by
  rw [(residual_energy A tf ν i).1]
  unfold residual energy R4Rounding.cost
  congr 1
  change (∑ j,(A i j*ν j)*row A ν j)=_
  apply sum_congr rfl;intro j _;ring

omit [DecidableEq I] in
/-- Integration in the root recovers exactly the first price moment of the site law. -/
theorem mean_uncovered (A : M I) (sy : symm A) (X ν : V I) {x : ℝ} (xp : 0<x) (mx : ∑ i,X i=x) :
    let π i := X i/x
    let d := row A ν
    let r := average ν d
    let W i := row A X i/x
    average π (residual A ν d r)=average ν (fun i=>d i*(1/2-W i)) := by
  intro π d r W
  have one : ∑ i,π i=1 := by dsimp [π];simp only [div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']
  have inner j : (∑ i,π i*(ν j*d j*A i j))=ν j*d j*W j := by
    change (∑ i,(X i/x)*(ν j*d j*A i j))=ν j*d j*((∑ i,A j i*X i)/x)
    rw [div_eq_mul_inv, mul_comm (∑ i,_),←mul_assoc,mul_sum]
    apply sum_congr rfl;intro i _;rw [sy i j];ring
  have e i : π i*residual A ν d r i=π i*(r/2)-∑ j,π i*(ν j*d j*A i j) := by
    unfold residual;rw [mul_sub,mul_sum]
  have f j : ν j*(d j*(1/2-W j)) = ν j*d j/2-ν j*d j*W j := by ring
  change (∑ i,π i*residual A ν d r i)=∑ j,ν j*(d j*(1/2-W j))
  simp only [e,f,sum_sub_distrib]
  rw [←sum_mul,one,one_mul,sum_comm]
  simp_rw [inner]
  simp only [div_eq_mul_inv,←sum_mul];rfl

omit [DecidableEq I] in
/-- A root with positive unoccupied mass attains at most the ratio of the two means. -/
theorem select_residual_ratio (π J m : V I) (law : capacities π) (j0 : ∀ i,0≤J i)
    (m0 : ∀ i,0≤m i) (positive : 0<average π m) :
    ∃ i, 0<π i ∧ 0<m i ∧ J i/m i≤average π J/average π m := by
  have existsGood : ∃ i,0<π i ∧ 0<m i := by
    by_contra! h
    have z i : π i*m i=0 := by
      rcases (law.1 i).eq_or_lt with same|p
      · simp [←same]
      · simp [le_antisymm (h i p) (m0 i)]
    change 0<∑ i,π i*m i at positive;simp [z] at positive
  obtain ⟨i,pi,mi⟩ := existsGood
  by_contra! h
  let c := average π J/average π m
  have lower k : c*(π k*m k)≤π k*J k := by
    rcases (law.1 k).eq_or_lt with p|p
    · simp [←p]
    rcases (m0 k).eq_or_lt with z|pos
    · simp [←z,mul_nonneg p.le (j0 k)]
    have strict := mul_lt_mul_of_pos_left ((lt_div_iff₀ pos).mp (h k p pos)) p
    linarith only [strict,show c*(π k*m k)=π k*(c*m k) by ring]
  have strict : c*(π i*m i)<π i*J i := by
    have v := mul_lt_mul_of_pos_left ((lt_div_iff₀ mi).mp (h i pi mi)) pi
    calc _ = π i*(c*m i) := by ring
         _ < _ := v
  have abs := sum_lt_sum (s:=univ) (fun k _=>lower k) ⟨i,mem_univ _,strict⟩
  rw [←mul_sum] at abs
  change c*average π m<average π J at abs
  rw [show c*average π m=average π J from div_mul_cancel₀ _ positive.ne'] at abs
  exact (lt_irrefl _ abs)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.uncovered_energy
#print axioms SparseHalfSuite.Cuts.mean_uncovered
#print axioms SparseHalfSuite.Cuts.select_residual_ratio
