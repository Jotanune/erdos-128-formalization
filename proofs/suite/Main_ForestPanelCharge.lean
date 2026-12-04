import Main_ForestPanelResidual
import Main_InsideResidual
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem panel_edge_charge (ν : V Y) (R : X→Y→Bool) (Q : Y→Y→Bool)
    (sym : ∀ i j,Q i j=Q j i) (triangle : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    (i j : X) (apart : ∀ u,¬(R i u=true ∧ R j u=true)) :
    let G u v := bit (Q u v)
    let d := row G ν
    let r := pairSum ν G
    0<r → average (degreeLaw ν d r) (fun u=>bit (!(R i u) && !(R j u)))=
       (localResidual ν Q R i+localResidual ν Q R j)/r := by
  intro G d r rp
  have dis u : bit (!(R i u) && !(R j u))=1-bit (R i u)-bit (R j u) := by
    have low := apart u;cases h : R i u <;> cases k : R j u <;> norm_num [bit,h,k] at low ⊢
  have mass : (∑ u,ν u*d u)=r := (pair_as_row ν G).symm
  apply (eq_div_iff rp.ne').mpr
  change (∑ u,(ν u*d u/r)*bit (!(R i u) && !(R j u)))*r=_
  rw [sum_mul]
  have term u : ν u*d u/r*bit (!(R i u) && !(R j u))*r=
      ν u*d u-ν u*(d u*bit (R i u))-ν u*(d u*bit (R j u)) := by rw [dis];field_simp;ring
  simp only [term,sum_sub_distrib,mass];rw [panel_residual_formula ν R Q sym triangle i,panel_residual_formula ν R Q sym triangle j]
  change r-_-_=r/2-(∑ u,ν u*(d u*bit (R i u)))+(r/2-(∑ u,ν u*(d u*bit (R j u))));ring

theorem panel_inside_bound (π : V X) (p : capacities π) (ν : V Y) (P : X→X→Bool) (R : X→Y→Bool) (Q : Y→Y→Bool)
    (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {x D m : ℝ} (xp : 0<x) (cap : ∀ i,0<π i → x*row (fun i j=>bit (P i j)) π i≤D)
    (low : ∀ i,m≤localResidual ν Q R i) :
    let G u v := bit (Q u v)
    let d := row G ν
    let r := pairSum ν G
    let δ := degreeLaw ν d r
    let a := x^2*pairSum π (fun i j=>bit (P i j))/2
    let J := average π (localResidual ν Q R)
    0<r → x^2/2*pairSum π (fun i j=>bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u))))≤
      (2*a*m+x*D*(J-m))/r := by
  intro G d r δ a J rp
  let A i j := bit (P i j)
  let f := localResidual ν Q R
  let g i := row A π i
  have price i j : bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u)))=A i j*((f i+f j)/r) := by
    cases edge : P i j with
    | false => simp [edge,A,bit]
    | true =>
      have paid := panel_edge_charge ν R Q qs large i j (small i j edge) rp
      simpa only [A,edge,bit,if_true,one_mul] using paid
  have sy : R3Spectral.symm A := fun i j=>congrArg bit (ps i j)
  have cut := inside_residual_bill A sy π f r
  have eq : pairSum π (fun i j=>A i j*((f i+f j)/r))/2=(∑ i,π i*g i*f i)/r := by
    rw [←cut];unfold pairSum;rw [Fintype.sum_prod_type];congr 1
    apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have upper := residual_charge A π f p.1 (fun i _=>low i) (D:=D/x)
    (fun i hi=>(le_div_iff₀ xp).mpr (by rw [mul_comm];exact cap i hi))
  rw [p.2,one_mul] at upper
  have e : 2*energy A π=pairSum π A := by rw [pair_as_row];change 2*((∑ i,π i*g i)/2)=(∑ i,π i*g i);ring
  rw [e] at upper
  simp_rw [price];rw [show x^2/2*pairSum π (fun i j=>A i j*((f i+f j)/r))=x^2*(pairSum π (fun i j=>A i j*((f i+f j)/r))/2) by ring,eq]
  apply (le_div_iff₀ rp).mpr
  have cancel : x^2*((∑ i,π i*g i*f i)/r)*r=x^2*(∑ i,π i*g i*f i) := by field_simp
  rw [cancel]
  have paid := mul_le_mul_of_nonneg_left upper (sq_nonneg x)
  change x^2*(∑ i,π i*g i*f i)≤x^2*(pairSum π A*m+(D/x)*(J-m)) at paid
  exact paid.trans_eq (by dsimp only [a];change x^2*(pairSum π A*m+(D/x)*(J-m))=2*(x^2*pairSum π A/2)*m+x*D*(J-m);field_simp;ring)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.panel_edge_charge
#print axioms SparseHalfSuite.Cuts.panel_inside_bound
