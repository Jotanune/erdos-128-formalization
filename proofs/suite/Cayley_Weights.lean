import Cayley_Eight
namespace SparseHalfSuite.Octagon
noncomputable section

theorem pair_weight {a : ℝ} (oddPhase : (cis (2*a))^4= -1) :
    4*(1-Real.cos (2*a))*(2*‖coefficient (cis (2*a))‖^2)=1 := by
  let c := ‖coefficient (cis (2*a))‖
  have eq := congrArg (fun z : ℂ=>‖z‖) (geometric oddPhase)
  simp only [norm_mul,chord,norm_div,norm_one,Complex.norm_ofNat] at eq
  change c*(2*|Real.sin a|)=1/2 at eq
  have es := congrArg (fun x : ℝ=>x^2) eq
  have h : 1-Real.cos (2*a)=2*|Real.sin a|^2 := by
    rw [sq_abs,Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq a]
  rw [h];change 4*(2*|Real.sin a|^2)*(2*c^2)=1
  nlinarith only [es]

theorem low_frequency :
    2*‖coefficient (cis (2*(Real.pi/8)))‖^2=(2+Real.sqrt 2)/4 := by
  have odds := eighth_root 1 (by decide)
  simp only [Nat.cast_one,one_mul] at odds
  have p := pair_weight odds
  have angle : 2*(Real.pi/8)=Real.pi/4 := by ring
  rw [angle,Real.cos_pi_div_four] at p
  rw [angle]
  let w := 2*‖coefficient (cis (Real.pi/4))‖^2
  change 4*(1-Real.sqrt 2/2)*w=1 at p
  change w=(2+Real.sqrt 2)/4
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith only [p,congrArg (fun r : ℝ => r*Real.sqrt 2) p,
    congrArg (fun r : ℝ=>w*r) sq]

theorem high_frequency :
    2*‖coefficient (cis (2*(3*Real.pi/8)))‖^2=(2-Real.sqrt 2)/4 := by
  have odds := eighth_root 3 (by decide)
  norm_num only [Nat.cast_ofNat] at odds
  have p := pair_weight odds
  have angle : 2*(3*Real.pi/8)=Real.pi-(Real.pi/4) := by ring
  rw [angle,Real.cos_pi_sub,Real.cos_pi_div_four] at p
  rw [angle]
  let w := 2*‖coefficient (cis (Real.pi-Real.pi/4))‖^2
  change 4*(1- -(Real.sqrt 2/2))*w=1 at p
  change w=(2-Real.sqrt 2)/4
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith only [p,congrArg (fun r : ℝ => r*Real.sqrt 2) p,
    congrArg (fun r : ℝ=>w*r) sq]
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.pair_weight
#print axioms SparseHalfSuite.Octagon.low_frequency
#print axioms SparseHalfSuite.Octagon.high_frequency
