import Main_ForestDegreeReference
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The selected root simultaneously minimizes the residual and witnesses
the purity bound. Its mark distribution is degree-biased on the other
shore, so the scalar denominator is the mean large-shore degree. -/
theorem common_root_purity (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν)
    (positive : ∀ i,0<ν i) (R : X→Y→Bool) (Q : Y→Y→Bool) (sym : ∀ i j,Q i j=Q j i)
    (triangle : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {D J : ℝ} (largest : ∀ i,row (fun i j=>bit (Q i j)) ν i≤D)
    (mean : average π (localResidual ν Q R)≤J) (sep : 6*J<pairSum ν (fun i j=>bit (Q i j)))
    (space : 2*J<D) :
    let d := row (fun i j=>bit (Q i j)) ν
    let r := pairSum ν (fun i j=>bit (Q i j))
    let δ := degreeLaw ν d r
    let K := gram π (fun b i=>signedBit (R b i))
    let Z := average δ (fun i=>average ν (fun j=>(K i j)^2))
    ∃ b : X,(∀ a,localResidual ν Q R b≤localResidual ν Q R a) ∧
       let m := localResidual ν Q R b
       0≤m ∧ m≤J ∧ capacities δ ∧
       2*(r-2*m-4*J)^2/(r*(1-2*m/D))≤Z := by
  intro d r δ K Z
  classical
  haveI : Nonempty X := by
    by_contra miss
    letI : IsEmpty X := not_nonempty_iff.mp miss
    have mass := p.2;simp at mass
  obtain ⟨b,_,best⟩:=exists_min_image univ (localResidual ν Q R) univ_nonempty
  let m := localResidual ν Q R b
  let μ := average π (localResidual ν Q R)
  have low a : m≤localResidual ν Q R a := best a (mem_univ a)
  have mn : 0≤m := div_nonneg (sum_nonneg (fun z _=>mul_nonneg (mul_nonneg (v.1 _) (v.1 _))
    (mul_nonneg (by simp [bit];split <;> norm_num) (by unfold neither bit;split <;> norm_num)))) (by norm_num)
  have small := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (low a) (p.1 a))
  rw [←sum_mul,p.2,one_mul] at small
  change m≤μ at small
  have mJ := small.trans mean
  have dp : 0<D := by linarith only [space,mJ,mn]
  have rp : 0<r := by change 6*J<r at sep;linarith only [sep,mJ,mn]
  have law : capacities δ := degree_law ν d v.1 (fun i=>sum_nonneg (fun j _=>mul_nonneg
    (by change 0≤bit (Q i j);cases h : Q i j <;> norm_num [h,bit]) (v.1 j))) (pair_as_row ν _).symm rp
  have sign : 0≤r-2*m-4*μ := by change 6*J<r at sep;linarith only [mJ,mean,sep]
  have spectral := degree_purity π p ν v positive R Q sym (R b) triangle largest
  dsimp only at spectral
  rw [root_residual_equals ν Q R triangle b,←mean_root_residual π ν Q R] at spectral
  have bound := spectral sign
  have pair : Z=pairSum ν (fun i j=>d i*K i j^2)/r := degree_law_pair ν d r (fun i j=>K i j^2)
  have pr : Z*r=pairSum ν (fun i j=>d i*K i j^2) := (eq_div_iff rp.ne').mp pair
  change 2*(r-2*m-4*μ)^2≤(1-2*m/D)*pairSum ν (fun i j=>d i*K i j^2) at bound
  rw [←pr] at bound
  refine ⟨b,low,mn,mJ,law,?_⟩
  have rat : 2*m/D<1 := (div_lt_one dp).mpr (by linarith only [space,mJ])
  apply (div_le_iff₀ (mul_pos rp (sub_pos.mpr rat))).mpr
  have s0 : 0≤r-2*m-4*J := by change 6*J<r at sep;linarith only [mJ,sep]
  have sq := mul_self_le_mul_self s0 (show r-2*m-4*J≤r-2*m-4*μ by linarith only [mean])
  nlinarith only [sq,bound]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.common_root_purity
