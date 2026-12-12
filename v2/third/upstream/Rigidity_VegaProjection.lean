import Rigidity_VegaCycle
open Finset
namespace SparseHalfSuite.Graphon.Vega
noncomputable section

/-- Cut down an overweight core proportionally. The formal outer profile
may have negative coordinates, so it only appears inside a distance. -/
theorem trim_zones (R : Fin 3→ℝ) (rn : ∀ i,0≤R i) {C : ℝ} (total : (∑ i,R i)=C) (large : 1/3<C) :
    let τ:=(1-3*C)/6
    let V i:=R i+τ
    let ratio:=(1/3)/C
    let H i:=ratio*R i
    0≤ratio ∧ ratio≤1 ∧ (∀ i,0≤H i) ∧ (∑ i,H i)=1/3 ∧
      2*(∑ i,|V i-H i|)≤3*(C-1/3) := by
  intro τ V ratio H
  have cp : 0<C := by linarith
  have rr : 0≤ratio := div_nonneg (by norm_num) cp.le
  have ru : ratio≤1 := (div_le_one cp).mpr large.le
  have eq (i : Fin 3) : V i-H i=(C-1/3)*(R i/C-1/2) := by
    dsimp [V,H,τ,ratio];field_simp;ring
  have bound i : |R i/C-1/2|≤1/2 := by
    have cap : R i≤C := total ▸ single_le_sum (s:=univ) (fun j _=>rn j) (mem_univ i)
    exact abs_le.mpr ⟨by linarith only [div_nonneg (rn i) cp.le],by linarith only [(div_le_one cp).mpr cap]⟩
  have abs i : |V i-H i|≤(C-1/3)/2 := by
    rw [eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr large.le)]
    nlinarith only [mul_le_mul_of_nonneg_left (bound i) (sub_nonneg.mpr large.le)]
  refine ⟨rr,ru,fun i=>mul_nonneg rr (rn i),?_,?_⟩
  · dsimp [H,ratio];rw [←mul_sum,total,div_mul_cancel₀ _ cp.ne']
  · rw [Fin.sum_univ_three];linarith only [abs 0,abs 1,abs 2]

theorem core_ceiling (P Q R : Fin 3→ℝ) (x y ε : ℝ) (yn : 0≤y)
    (total : (∑ i,R i)+(∑ i,P i)+(∑ i,Q i)+x+y=1)
    (lowP : ∀ i,1/3-ε≤R i+(∑ j,Q j)-Q i+x)
    (centre : 1/3-ε≤(∑ j,P j)+y) : (∑ i,R i)≤1/3+(x+y)+5*ε := by
  have combine:=add_le_add (add_le_add (lowP 0) (lowP 1)) (lowP 2)
  simp only [Fin.sum_univ_three] at total combine centre ⊢
  linarith only [total,combine,centre,yn]

theorem repaired_distance (P Q R : Fin 3→ℝ) (rn : ∀ i,0≤R i) (x y ε : ℝ)
    (zn : 0≤x+y) (en : 0≤ε) (C : ℝ) (total : (∑ i,R i)=C)
    (ceiling : C≤1/3+(x+y)+5*ε)
    (outer : (∑ i,|P i-(R i+(1-3*C)/6)|)+(∑ i,|Q i-(R i+(1-3*C)/6)|)≤3*(x+y)+18*ε) :
    ∃ (ratio : ℝ),0≤ratio ∧ ratio≤1 ∧ ratio*C≤1/3 ∧
      let H i:=ratio*R i+(1-3*(ratio*C))/6
      (∀ i,0≤H i) ∧ (1-ratio)*C+(∑ i,|P i-H i|)+(∑ i,|Q i-H i|)+(x+y)≤8*(x+y)+38*ε := by
  by_cases small : C≤1/3
  · refine ⟨1,by norm_num,le_rfl,by simpa using small,?_⟩
    dsimp only; simp only [one_mul,sub_self,zero_mul,zero_add]
    exact ⟨fun i=>by linarith only [rn i,small],by linarith only [outer,zn,en]⟩
  · have large:=lt_of_not_ge small
    obtain ⟨rr,ru,hn,_,charge⟩:=trim_zones R rn total large
    let ratio:=(1/3)/C
    have id : ratio*C=1/3 := div_mul_cancel₀ _ (show C≠0 by linarith)
    refine ⟨ratio,rr,ru,id.le,?_⟩
    dsimp only;rw [id]
    have zero : (1-3*(1/3:ℝ))/6=0 := by norm_num
    simp only [zero,add_zero]
    have triangle (U : Fin 3→ℝ) : (∑ i,|U i-ratio*R i|)≤
        (∑ i,|U i-(R i+(1-3*C)/6)|)+(∑ i,|(R i+(1-3*C)/6)-ratio*R i|) := by
      rw [←sum_add_distrib];exact sum_le_sum fun i _=>abs_sub_le _ _ _
    have core : (1-ratio)*C=C-1/3 := by rw [sub_mul,one_mul,id]
    exact ⟨hn,by linarith only [outer,charge,core,triangle P,triangle Q,ceiling]⟩
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.trim_zones
#print axioms SparseHalfSuite.Graphon.Vega.core_ceiling
#print axioms SparseHalfSuite.Graphon.Vega.repaired_distance
