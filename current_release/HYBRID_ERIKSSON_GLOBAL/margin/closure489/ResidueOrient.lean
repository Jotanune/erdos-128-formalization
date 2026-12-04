import ResidueEnvelope
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open GlobalDensityBridge
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem split_lower (A:M I) (tr:R4Sphere.TF A) (w X Y:V I) (hw:capacities w)
    (xn:∀ v,0≤X v) (yn:∀ v,0≤Y v) (tot:∀ v,X v+Y v=w v)
    {i:ℝ} (floor:∀ Z,i ≤ insideCost A w Z) : i≤energy A X+energy A Y := by
  have cmp:(fun v=>w v-X v)=Y := by funext v;linarith only [tot v]
  have ticket:R4Rounding.HasSplit A (energy A X+energy A Y) w := by
    refine ⟨X,fun j=>⟨xn j,by linarith only [tot j,yn j]⟩,?_⟩
    rw [cmp]
  obtain ⟨Z,_,paid,_⟩:=minimum_from_split A tr hw ticket
  exact (floor Z).trans paid

private theorem energy_plus (A:M I) (tr:R4Sphere.TF A) (X Y:V I) :
    energy A (X+Y)=energy A X+energy A Y+form A X Y := by
  simpa only [one_mul,one_pow,mul_one] using R4Rounding.splitCost A tr.symmetry X Y 1 1

private theorem left_plus (A:M I) (X Y Vv:V I) : form A (X+Y) Vv=form A X Vv+form A Y Vv := by
  simpa only [one_mul] using form_add_left A X Y Vv 1 1

private theorem right_plus (A:M I) (X Y Vv:V I) : form A X (Y+Vv)=form A X Y+form A X Vv := by
  simpa only [one_mul] using form_add_right A X Y Vv 1 1

theorem orient_two_cuts (A:M I) (tr:R4Sphere.TF A) (w X Y W:V I) (hw:capacities w)
    (xn:∀ v,0≤X v) (yn:∀ v,0≤Y v) (wn:∀ v,0≤W v)
    (tot:X+Y+W=w) (ex:energy A X=0) (ey:energy A Y=0)
    {i:ℝ} (floor:∀ Z,i ≤ insideCost A w Z) (Z:Finset I) :
    2*i≤energy A w-form A X Y-energy A W+2*insideCost A W Z := by
  let U:=shore W Z
  let Vv:=shore W Zᶜ
  have odds:U+Vv=W:=shore_decomposition W Z
  have un (j:I):0≤U j:=by by_cases h:j∈Z <;> simp [U,shore,h,wn]
  have vn (j:I):0≤Vv j:=by by_cases h:j∈Z <;> simp [Vv,shore,h,wn]
  have degree (j:I) := congrFun odds j
  have mass (j:I) := congrFun tot j
  have T1:=split_lower A tr w (X+U) (Y+Vv) hw
    (fun j=>add_nonneg (xn j) (un j)) (fun j=>add_nonneg (yn j) (vn j))
    (fun j=>by have h:=degree j;have k:=mass j;simp only [Pi.add_apply] at *;linarith only [h,k]) floor
  have T2:=split_lower A tr w (X+Vv) (Y+U) hw
    (fun j=>add_nonneg (xn j) (vn j)) (fun j=>add_nonneg (yn j) (un j))
    (fun j=>by have h:=degree j;have k:=mass j;simp only [Pi.add_apply] at *;linarith only [h,k]) floor
  have global:=energy_plus A tr (X+Y) W
  rw [tot,energy_plus A tr,left_plus,←odds] at global
  simp only [right_plus] at global
  rw [odds] at global
  simp only [energy_plus A tr,ex,ey] at T1 T2
  change _≤energy A w-form A X Y-energy A W+2*(energy A U+energy A Vv)
  linarith only [global,T1,T2,ex,ey]

theorem edge_cut_residual_rows (A:M I) (tr:R4Sphere.TF A) (w:V I) (hw:capacities w)
    (u v:I) (edge:A u v=1) (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL)
    {i:ℝ} (floor:∀ Z,i ≤ insideCost A w Z) :
    let X:=neighborMass A w u
    let Y:=neighborMass A w v
    let W j:=w j-X j-Y j
    let r:=∑ j,W j
    let e:=energy A W
    0≤energy A w-form A X Y-e+2*ra*r^2+4*rd*e-2*i ∧
    0≤energy A w-form A X Y-e+2*sa*r^2+4*sd*e-2*i := by
  intro X Y W r e
  have nn (a j:I):0≤neighborMass A w a j := by
    rcases tr.entries a j with k|k <;> simp [neighborMass,k,hw.1]
  have wn (j:I):0≤W j:=by
    have h:=mul_le_mul_of_nonneg_right (neighbors_disjoint A tr edge j) (hw.1 j)
    dsimp [W,X,Y,neighborMass];rw [add_mul,one_mul] at h;linarith only [h]
  have tot:X+Y+W=w:=by funext j;change X j+Y j+(w j-X j-Y j)=_;ring
  obtain ⟨Z,_,l,h⟩:=submeasure_residue_prices A tr W wn pa bc
  change insideCost A W Z≤ra*r^2+2*rd*e at l
  change insideCost A W Z≤sa*r^2+2*sd*e at h
  have orient:=orient_two_cuts A tr w X Y W hw (nn u) (nn v) wn tot
    (neighbor_zero A tr w u) (neighbor_zero A tr w v) floor Z
  change 2*i≤energy A w-form A X Y-e+2*insideCost A W Z at orient
  constructor <;> linarith only [l,h,orient]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.edge_cut_residual_rows


