import Main_ForestDefect
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Covariance bound using the absolute bias of the same crossing-price observation. -/
theorem centered_residual (ν d W : V I) (law : capacities ν) (range : ∀ i,0<ν i → 0≤W i ∧ W i≤1) :
    let r := average ν d
    let L := average ν W
    let V := average ν (fun i=>(d i-r)^2)
    let J := average ν (fun i=>d i*(1/2-W i))
    let P := average ν (fun i=>max 0 (2*W i-1))
    let B := average ν (fun i=>|2*W i-1|)
    B=1+2*P-2*L ∧ B≤1 ∧ J≤r*(1/2-L)+Real.sqrt (V*B)/2 := by
  intro r L V J P B
  let f i := d i-r
  let g i := 1-2*W i
  have one i : |2*W i-1|=1+2*max 0 (2*W i-1)-2*W i := by
    rcases le_total (2*W i-1) 0 with a|a
    · rw [abs_of_nonpos a,max_eq_left a];ring
    · rw [abs_of_nonneg a,max_eq_right a];ring
  have part i : ν i*|2*W i-1|=ν i+2*(ν i*max 0 (2*W i-1))-2*(ν i*W i) := by rw [one];ring
  have same : B=1+2*P-2*L := by
    change (∑ i,ν i*|2*W i-1|)=_
    simp only [part,sum_sub_distrib,sum_add_distrib,←mul_sum,law.2];rfl
  have bnd i (p : 0<ν i) : |2*W i-1|≤1 := abs_le.mpr ⟨by linarith [(range i p).1],by linarith [(range i p).2]⟩
  refine ⟨same,average_cap ν law _ 1 bnd,?_⟩
  have v0 : 0≤V := sum_nonneg (fun i _=>mul_nonneg (law.1 i) (sq_nonneg _))
  have b0 : 0≤B := sum_nonneg (fun i _=>mul_nonneg (law.1 i) (abs_nonneg _))
  let C := average ν (fun i=>f i*g i)
  have sch := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r:=fun i=>ν i*(f i*g i)) (f:=fun i=>ν i*(f i)^2) (g:=fun i=>ν i*(g i)^2)
    (fun i _=>mul_nonneg (law.1 i) (sq_nonneg _)) (fun i _=>mul_nonneg (law.1 i) (sq_nonneg _)) (fun i _=>by ring)
  change C^2≤V*average ν (fun i=>(g i)^2) at sch
  have second : average ν (fun i=>(g i)^2)≤B := by
    apply sum_le_sum;intro i _
    rcases (law.1 i).eq_or_lt with z|p
    · simp [←z]
    apply mul_le_mul_of_nonneg_left _ p.le
    have e : (g i)^2=|2*W i-1|^2 := by rw [sq_abs];dsimp [g];ring
    change (g i)^2≤|2*W i-1|
    rw [e,pow_two];exact mul_le_of_le_one_right (abs_nonneg _) (bnd i p)
  have bound := sch.trans (mul_le_mul_of_nonneg_left second v0)
  have root : C≤Real.sqrt (V*B) := by
    by_contra! h
    have ex := mul_self_lt_mul_self (Real.sqrt_nonneg _) h
    nlinarith only [bound,ex,Real.sq_sqrt (mul_nonneg v0 b0)]
  have decomp i : ν i*(f i*g i)=2*(ν i*(d i*(1/2-W i)))-r*ν i+2*r*(ν i*W i) := by dsimp [f,g];ring
  have sum : C=2*J-r+2*r*L := by
    change (∑ i,ν i*(f i*g i))=_
    simp only [decomp,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one];rfl
  nlinarith only [sum,root]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.centered_residual
