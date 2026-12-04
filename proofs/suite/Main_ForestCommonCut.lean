import Main_ForestCommonRoot
import Main_ForestPanelCharge
import Main_ForestMarkBias
import Main_MarkedLottery
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The purity discount, the small-shore interior and the skew use one
minimum residual, from one original cut. This is the scalar consumer of
the two bounds delivered by the site duals. -/
theorem common_degree_cut (P : X→X→Bool) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) (positive : ∀ i,0<ν i)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {x y T D Dₓ J : ℝ} (xp : 0<x) (yp : 0<y) (total : x+y=1) (tp : 0<T)
    (DX : 0≤Dₓ) (left : ∀ i,0<π i → x*row (fun i j=>bit (P i j)) π i≤Dₓ)
    (right : ∀ i,row (fun i j=>bit (Q i j)) ν i≤D)
    (mean : average π (localResidual ν Q R)≤J)
    (sep : 6*J<pairSum ν (fun i j=>bit (Q i j))) (room : 2*J<D) :
    let G u v := bit (Q u v)
    let d := row G ν
    let r := pairSum ν G
    let W j := average π (fun i=>bit (R i j))
    let L := average π (fun i=>average ν (fun j=>bit (R i j)))
    let msign i := average ν (fun j=>signedBit (R i j))
    let M := average π (fun i=>|msign i|)
    let H := average ν (fun j=>d j*|2*W j-1|)/r
    let a := x^2*pairSum π (fun i j=>bit (P i j))/2
    let A := blockGraph (fun i j=>bit (P i j)) G (fun i j=>bit (R i j))
    let w := mixedMass x y π ν
    T≤beta A w → ∀ i : ℝ,(∀ S,i ≤ insideCost A w S) →
    ∃ b : X,(∀ o,localResidual ν Q R b≤localResidual ν Q R o) ∧
      let m := localResidual ν Q R b
      let F := 2*(r-2*m-4*J)^2/(r*(1-2*m/D))
      let C := (2*a*m+x*Dₓ*(J-m))/r+y^2*J+x*y*(L/2-(F-M*H)/4)
      let z := min (y*M+x*H) (max 0 (energy A w-4*T)/(4*T))
      0≤m ∧ m≤J ∧ i≤C ∧ 2*T≤C+max 0 (energy A w-4*T)*z-2*T*z^2 := by
  intro G d r W L msign M H a A w bad i lb
  let δ := degreeLaw ν d r
  let K := gram π (fun b i=>signedBit (R b i))
  let Z := average δ (fun i=>average ν (fun j=>(K i j)^2))
  obtain ⟨b,low,mn,mJ,law,pure⟩:=common_root_purity π p ν v positive R Q qs large right mean sep room
  let m := localResidual ν Q R b
  let F := 2*(r-2*m-4*J)^2/(r*(1-2*m/D))
  change F≤Z at pure
  have rp : 0<r := by change 6*J<r at sep;linarith only [sep,mn,mJ]
  have marked := marked_necessary P Q R ps qs π ν δ p v law xp.le yp.le total tp small large bad i lb
  let Ax := pairSum π (fun i j=>bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u))))
  let By := pairSum ν (fun i j=>bit (Q i j)*average π (fun a=>neither R a i j))
  let C₀ := x^2/2*Ax+y^2/2*By+x*y*(L/2-(Z-M*H)/4)
  let C := (2*a*m+x*Dₓ*(J-m))/r+y^2*J+x*y*(L/2-(F-M*H)/4)
  let price := max 0 (energy A w-4*T)
  let z := min (y*M+x*H) (price/(4*T))
  dsimp only at marked
  rw [marked_bias_denominator π p ν d R rp] at marked
  change i≤C₀ ∧ 2*T≤C₀+price*z-2*T*z^2 at marked
  have bx := panel_inside_bound π p ν P R Q ps qs small large xp left low rp
  have id : average π (localResidual ν Q R)=By/2 := mean_root_residual π ν Q R
  change x^2/2*Ax≤(2*a*m+x*Dₓ*(average π (localResidual ν Q R)-m))/r at bx
  have xx : x^2/2*Ax≤(2*a*m+x*Dₓ*(J-m))/r := bx.trans (div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right mean m) (mul_nonneg xp.le DX)) _) rp.le)
  rw [id] at mean
  have yy := mul_le_mul_of_nonneg_left mean (sq_nonneg y)
  have disc := mul_le_mul_of_nonneg_left (show L/2-(Z-M*H)/4≤L/2-(F-M*H)/4 by linarith only [pure]) (mul_nonneg xp.le yp.le)
  have cap : C₀≤C := by dsimp only [C₀,C];linarith only [xx,yy,disc]
  refine ⟨b,low,mn,mJ,marked.1.trans cap,?_⟩
  change 2*T≤C+price*z-2*T*z^2;linarith only [marked.2,cap]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.common_degree_cut
