import Main_ForestCommonRoot
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

theorem uniform_discount_monotone {J v b : ℝ} (j : 0≤J) (sep : 4*J<v) (bound : v≤b) :
    (v-4*J)^2/v≤(b-4*J)^2/b := by
  have v0 : 0<v := by linarith only [sep,j]
  have squares := mul_le_mul sep.le (sep.le.trans bound) (by linarith only [j] : 0≤4*J) v0.le
  apply (div_le_div_iff₀ v0 (v0.trans_le bound)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr bound) (sub_nonneg.mpr squares)]

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Purity of the cut with the second mark sampled uniformly in the
normalized shore. The bipartite block is cut by the very root whose
residual appears in the hypothesis. -/
theorem uniform_root_purity (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν)
    (Q : Y→Y→Bool) (R : X→Y→Bool)
    (disjoint : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    (b : X) {J : ℝ} (m : localResidual ν Q R b≤J) (mean : average π (localResidual ν Q R)≤J)
    (j0 : 0≤J) :
    let r := pairSum ν (fun i j=>bit (Q i j))
    let K := gram π (fun a z=>signedBit (R a z))
    6*J<r → 2*(r-6*J)^2/(r-2*J)≤pairSum ν (fun i j=>(K i j)^2) := by
  intro r K sep
  let B := across Q (R b)
  let A := fun i j=>bit (Q i j)
  let u := pairSum ν (fun i j=>bit (B i j))
  let tr := pairSum ν (fun i j=>if B i j then K i j else 0)
  have cost := root_residual_equals ν Q R disjoint b
  have mass : r-u=2*localResidual ν Q R b := by
    have d : pairSum ν (fun i j=>A i j-bit (B i j))=r-u := by simp [A,r,u,pairSum,mul_sub,sum_sub_distrib]
    change pairSum ν (fun i j=>A i j-bit (B i j))/2=_ at cost
    linarith only [cost,d]
  have floor : r-2*J≤u := by linarith only [mass,m]
  have strong : 4*J<r-2*J := by linarith only [sep]
  have up : 0<u := by linarith only [j0,strong,floor]
  have gain := trace_deficit π p ν v.1 R Q (R b) disjoint
  dsimp only at gain
  rw [←mean_root_residual,root_residual_equals ν Q R disjoint b] at gain
  change r-2*localResidual ν Q R b-4*average π (localResidual ν Q R)≤ -tr at gain
  have cut : u-4*J≤ -tr := by linarith only [gain,mean,mass]
  have size := mul_self_le_mul_self (show 0≤u-4*J by linarith only [strong,floor]) cut
  have cs := weighted_trace π p.1 (fun a z=>signedBit (R a z)) ν (fun _=>1) v.1 (fun _=>zero_le_one)
    (R b) B (fun i j hh=>((show Q i j=true ∧ R b i≠R b j by simpa [B,across] using hh).2))
    (fun _ _ _=>by norm_num)
  simp only [one_mul,inv_one] at cs
  change 2*tr^2≤u*pairSum ν (fun i j=>(K i j)^2) at cs
  have ratio := uniform_discount_monotone j0 strong floor
  have adj : r-2*J-4*J=r-6*J := by ring
  rw [adj] at ratio
  have last : (u-4*J)^2/u≤pairSum ν (fun i j=>(K i j)^2)/2 := by
    apply (div_le_iff₀ up).mpr;nlinarith only [size,cs]
  have both := ratio.trans last
  rw [show 2*(r-6*J)^2/(r-2*J)=2*((r-6*J)^2/(r-2*J)) by ring]
  linarith only [both]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.uniform_discount_monotone
#print axioms SparseHalfSuite.Cuts.uniform_root_purity
