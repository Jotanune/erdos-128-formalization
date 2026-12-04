import Main_ForestCellGrid
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- End-to-end physical implication of a joint-moment terminal. Its external
numerical premise is a grid of scalar interval comparisons. The cut,
its signed roots and the two physical purchases are constructed in Lean. -/
theorem moment_terminal (P : X→X→Bool) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i) (π : V X) (ν : V Y)
    (p : capacities π) (v : capacities ν) (positive : ∀ i,0<ν i)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    (z : CutAmounts) (xp : 0<z.x) (yp : 1/2<z.y) (total : z.x+z.y=1) (tp : 0<z.t)
    (spos : 0<z.s) (DX : 0≤z.Dx) (alpha : z.α≤1/2) (sep : 6*z.J<z.r) (room : 2*z.J<z.D)
    (grid : DegreeGrid z) :
    let G i j := bit (Q i j)
    let Gx i j := bit (P i j)
    let A := blockGraph Gx G (fun b i=>bit (R b i))
    let w := mixedMass z.x z.y π ν
    let d := row G ν
    let W j := average π (fun i=>bit (R i j))
    R4Sphere.TF A → pairSum ν G=z.r → z.x^2*pairSum π Gx/2=z.a →
    average π (fun i=>average ν (fun j=>bit (R i j)))=z.L → energy A w=z.P →
    (∀ S,z.i ≤ insideCost A w S) →
    (∀ i,0<π i → z.x*row Gx π i≤z.Dx) → (∀ i,d i≤z.D) →
    (∀ i,0<π i → z.y*average ν (fun j=>bit (R i j))≤z.α) →
    average ν (fun j=>d j*(1/2-W j))≤z.J → average ν (fun j=>d j*|2*W j-1|)≤z.r*z.H →
    beta A w<z.t := by
  intro G Gx A w d W tf rId aId LId PId minimum degree largest ind residual bias
  by_contra! bad
  let l i := average ν (fun j=>bit (R i j))
  let M := average π (fun i=>|average ν (fun j=>signedBit (R i j))|)
  let H := average ν (fun j=>d j*|2*W j-1|)/z.r
  have jp : 0≤z.J := by
    have non := sum_nonneg (s:=univ) (fun i _=>mul_nonneg (p.1 i)
      (show 0≤localResidual ν Q R i from div_nonneg (sum_nonneg (fun e _=>mul_nonneg (mul_nonneg (v.1 _) (v.1 _))
        (mul_nonneg (show 0≤bit _ from by unfold bit;split <;> norm_num) (by unfold neither bit;split <;> norm_num)))) (by norm_num)))
    change 0≤average π (localResidual ν Q R) at non
    exact non.trans ((panel_residual_average π p ν R Q qs large).trans_le residual)
  have rp : 0<z.r := by linarith only [sep,jp]
  have δlaw := degree_law ν d v.1 (fun i=>sum_nonneg (fun j _=>mul_nonneg
      (show 0≤G i j from by change 0≤bit (Q i j);cases h : Q i j <;> norm_num [h,bit]) (v.1 j)))
      ((pair_as_row ν G).symm.trans rId) rp
  have HId := marked_bias_denominator π p ν d R rp
  change _=H at HId
  have H1 : H≤1 := HId ▸ average_cap (degreeLaw ν d z.r) δlaw _ 1 (fun j _=>marked_absolute_cap π p (fun i=>R i j))
  have H0 : 0≤H := HId ▸ sum_nonneg (fun j _=>mul_nonneg (δlaw.1 j) (abs_nonneg _))
  have Hcap : H≤z.H := (div_le_iff₀ rp).mpr (by rw [mul_comm];exact bias)
  have DD := average_cap π p (fun i=>z.x*row Gx π i) z.Dx degree
  rw [avg_scale,←pair_as_row] at DD
  have inside : 2*z.a≤z.x*z.Dx := by rw [←aId];nlinarith only [mul_le_mul_of_nonneg_left DD xp.le]
  have physical := common_degree_cut P Q R ps qs π ν p v positive small large xp (by linarith : 0<z.y) total tp DX degree largest
    ((panel_residual_average π p ν R Q qs large).trans_le residual) (rId ▸ sep) room bad z.i minimum
  obtain ⟨b,least,m0,mj,first,second⟩:=physical
  let m := localResidual ν Q R b
  have bounds := physical_skew_bounds Gx Q R π p ν v xp.le yp total alpha m0 (fun i _=>least i) tf bad
    (by change 0<(energy G ν-z.t/z.y^2)/(1-1/(2*z.y));rw [show energy G ν=z.r/2 by rw [←rId,pair_as_row];rfl];exact spos) ind
  have mu : energy G ν=z.r/2 := by rw [←rId,pair_as_row];rfl
  dsimp only at first second bounds
  change average π l=z.L at LId
  change (average π (fun i=>average ν (fun j=>bit (R i j))))=z.L at LId
  rw [rId,aId,LId] at first
  rw [rId,aId,LId,PId] at second
  rw [mu,LId] at bounds
  have half : 2*(z.r/2)=z.r := by ring
  simp only [half] at bounds
  exact scalar_grid_excludes z grid xp.le (by linarith) total tp inside m0 mj
    (show 0≤M from sum_nonneg (fun i _=>mul_nonneg (p.1 i) (abs_nonneg _))) bounds.1 H0 H1 Hcap
    bounds.2.1 bounds.2.2 first second
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.moment_terminal
