import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem residual_removal (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y T : ℝ} (yp : 1/2<y) (mass : ∑ i,X i=1-y)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (b : I) :
    let l := row A ν b
    let q := 1-1/(2*y)
    let μ := energy A ν
    let s := (μ-T/y^2)/q
    let J := energy A (fun i=>ν i-neighborMass A ν b i)
    q≤1-l → s*(2*l-1)≤s-2*μ-2*(1-q/(1-l))*J := by
  intro l q μ s J room
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have rem : 0<1-l := q0.trans_le room
  let k := q/(1-l)
  have k0 : 0≤k := div_nonneg q0.le rem.le
  have k1 : k≤1 := (div_le_one rem).mpr room
  have kq : k*(1-l)=q := div_mul_cancel₀ _ rem.ne'
  have sq : s*q=μ-T/y^2 := div_mul_cancel₀ _ q0.ne'
  have cost := paired_profiles A tf X ν x0 law y0 mass bad b 1 (1-k) zero_le_one le_rfl (by linarith) (by linarith)
  have pay := (cost (by change 1*l+(1-k)*(1-l)=1/(2*y);dsimp only [q] at kq;linarith only [kq])).1
  let e := form A (neighborMass A ν b) ν
  have split : J=μ-e := (residual_energy A tf ν b).1
  change T/y^2≤priceBill μ e 1 (1-k) at pay
  have bill : priceBill μ e 1 (1-k)=μ-k*(μ+(1-k)*J) := by unfold priceBill;rw [split];ring
  rw [bill] at pay
  have scaled := mul_le_mul_of_nonneg_right pay rem.le
  have clear : (μ-k*(μ+(1-k)*J))*(1-l)=μ*(1-l)-q*(μ+(1-k)*J) := by rw [←kq];ring
  rw [clear] at scaled
  have prov : q*(μ+(1-k)*J)≤q*(s*(1-l)) := by linear_combination scaled-(1-l)*sq
  have bound := le_of_mul_le_mul_left prov q0
  change s*(2*l-1)≤s-2*μ-2*(1-k)*J
  linarith only [bound]

theorem corrected_skew {q rest c s m J C σ v : ℝ} (q0 : 0≤q) (room : q<rest) (rc : rest≤c)
    (m0 : 0≤m) (floor : m≤J) (s0 : 0<s) (price : s*v≤σ-2*(1-q/c)*J)
    (cap : (σ-2*(1-q/rest)*m)/s≤C) : v≤C := by
  have rp : 0<rest := q0.trans_lt room
  have cp := rp.trans_le rc
  have factor : 0≤1-q/rest := sub_nonneg.mpr ((div_le_one rp).mpr room.le)
  have frac : q/c≤q/rest := div_le_div_of_nonneg_left q0 rp rc
  have delta := mul_le_mul (show 1-q/rest≤1-q/c by linarith) floor m0 (by linarith)
  apply le_trans ((le_div_iff₀ s0).mpr ?_) cap
  linarith only [price,delta]

omit [DecidableEq I] in
theorem mean_skew (π : V I) (p : capacities π) (m : V I) {L C : ℝ}
    (avg : average π m=2*L-1) (upper : ∀ i,0<π i → m i≤C) :
    2*L-1≤C ∧ average π (fun i=>|m i|)≤1-2*L+2*max 0 C := by
  have first := average_cap π p m C upper
  have point i (hi : 0<π i) : |m i|+m i≤2*max 0 C := by
    rcases le_total (m i) 0 with pos|neg
    · rw [abs_of_nonpos pos];linarith [le_max_left 0 C]
    · rw [abs_of_nonneg neg];linarith [upper i hi,le_max_right 0 C]
  have estimate := average_cap π p (fun i=>|m i|+m i) (2*max 0 C) point
  change average π ((fun i=>|m i|)+m)≤_ at estimate
  rw [map_add,avg] at estimate
  exact ⟨avg ▸ first,by linarith only [estimate]⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.residual_removal
#print axioms SparseHalfSuite.Cuts.corrected_skew
#print axioms SparseHalfSuite.Cuts.mean_skew
