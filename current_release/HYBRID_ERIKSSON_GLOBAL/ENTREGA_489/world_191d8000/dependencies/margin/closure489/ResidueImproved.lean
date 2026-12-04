import ResidueDilution
import ResidueOrient
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open GlobalDensityBridge
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable abbrev ta : ℝ := 443/12275
noncomputable abbrev td : ℝ := 12/491

theorem single_diluted_price (A:M I) (tr:R4Sphere.TF A) (w:V I) (hw:capacities w)
    (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL) :
    ∃ S, insideCost A w S≤ta+td*(2*energy A w) := by
  let z:=2*energy A w
  obtain ⟨S,mi,m,g,_,_,tail⟩:=local_minimum_prices A tr w hw pa bc
  refine ⟨S,?_⟩
  change insideCost A w S≤ta+td*z
  change insideCost A w S≤z/4 at g
  by_cases lo:z≤4/25
  · dsimp [ta,td];linarith only [lo,g]
  by_cases mid:z≤1243/5000
  · have c:=tail (Or.inl mid)
    dsimp [ta,td];linarith only [lo,c]
  by_cases high:z≤1243/4700
  · obtain ⟨Q,p⟩:=dilute_to_low_tail A tr w hw bc (le_of_not_ge mid)
    change insideCost A w Q≤(200/1243)*z at p
    dsimp [ta,td];linarith only [p,high,mi Q]
  · dsimp [ta,td];linarith only [high,m]

theorem submeasure_diluted_price (A:M I) (tr:R4Sphere.TF A) (W:V I) (nn:∀ v,0≤W v)
    (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL) :
    ∃ S, insideCost A W S≤ta*(∑ v,W v)^2+2*td*energy A W := by
  let r:=∑ v,W v
  have rn:0≤r:=sum_nonneg (fun v _=>nn v)
  rcases rn.eq_or_lt with zero|pos
  · have wz:W=fun _=>0 := by
      funext v
      have up:W v≤r:=single_le_sum (fun j _=>nn j) (mem_univ v)
      exact le_antisymm (zero ▸ up) (nn v)
    exact ⟨∅,by simp [wz,insideCost,energy,R4Rounding.cost,shore,form,row]⟩
  let ν v:=W v/r
  have hw:capacities ν := ⟨fun v=>div_nonneg (nn v) pos.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ pos.ne'⟩
  have res: (fun v=>r*ν v)=W := by funext v;dsimp [ν];field_simp
  have scale (S:Finset I):insideCost A W S=r^2*insideCost A ν S:=res ▸ cut_homogeneous A ν r S
  have es:energy A W=r^2*energy A ν:=res ▸ R4Rounding.costScale A ν r
  obtain ⟨S,b⟩:=single_diluted_price A tr ν hw pa bc
  refine ⟨S,?_⟩
  rw [scale,es]; change _ ≤ ta*r^2+2*td*(r^2*energy A ν)
  nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg r)]

theorem edge_cut_diluted_row (A:M I) (tr:R4Sphere.TF A) (w:V I) (hw:capacities w)
    (u v:I) (edge:A u v=1) (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL)
    {i:ℝ} (floor:∀ Z,i ≤ insideCost A w Z) :
    let X:=neighborMass A w u
    let Y:=neighborMass A w v
    let W j:=w j-X j-Y j
    let r:=∑ j,W j
    let e:=energy A W
    0≤energy A w-form A X Y-e+2*ta*r^2+4*td*e-2*i := by
  intro X Y W r e
  have nn (a j:I):0≤neighborMass A w a j := by
    rcases tr.entries a j with k|k <;> simp [neighborMass,k,hw.1]
  have wn (j:I):0≤W j:=by
    have h:=mul_le_mul_of_nonneg_right (neighbors_disjoint A tr edge j) (hw.1 j)
    dsimp [W,X,Y,neighborMass];rw [add_mul,one_mul] at h;linarith only [h]
  have tot:X+Y+W=w:=by funext j;change X j+Y j+(w j-X j-Y j)=_;ring
  obtain ⟨Z,h⟩:=submeasure_diluted_price A tr W wn pa bc
  change insideCost A W Z≤ta*r^2+2*td*e at h
  have orient:=orient_two_cuts A tr w X Y W hw (nn u) (nn v) wn tot
    (neighbor_zero A tr w u) (neighbor_zero A tr w v) floor Z
  change 2*i≤energy A w-form A X Y-e+2*insideCost A W Z at orient
  linarith only [h,orient]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.edge_cut_diluted_row
