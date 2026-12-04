import Main_SmallCutScalar
import Main_ForestPureMoment
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem b03_tight_pure_price (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y T : ℝ} (base : 488999/20000000≤T) (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (bad : T≤beta A (fun i=>X i+y*ν i))
    (cap : energy A ν≤83/800) : T≤y*(1-y)*energy A ν := by
  let μ := energy A ν
  let p := 1/(2*y)
  let q := 1-p
  have monotone := mul_nonneg (sub_nonneg.mpr cap)
    (show 0≤(1+488999/5000000)+2*(488999/5000000)-(3+4*(488999/5000000))*(83/800+μ) by dsimp [μ];linarith)
  have guard : μ-4*(488999/20000000)+(4*(488999/20000000)+μ)^2/(1+4*(488999/20000000))<(2*μ)^2 := by
    change 0≤(83/800-μ)*_ at monotone
    have m : (4*(488999/20000000)+μ)^2 < ((2*μ)^2-(μ-4*(488999/20000000)))*(1+4*(488999/20000000)) := by nlinarith only [monotone]
    have h := (div_lt_iff₀ (by norm_num : (0:ℝ)<1+4*(488999/20000000))).mpr m
    linarith only [h]
  have t0 : 0≤T := by linarith
  have monotoneK : μ-4*T+(4*T+μ)^2/(1+4*T)≤μ-4*(488999/20000000)+(4*(488999/20000000)+μ)^2/(1+4*(488999/20000000)) := by
    have pos : 0<1+4*T := by linarith
    have h := mul_nonneg (show 0≤4*T-4*(488999/20000000) by linarith) (sq_nonneg (1-μ))
    apply (le_of_mul_le_mul_right _ pos)
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    apply sub_nonneg.mp
    apply (le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<1+4*(488999/20000000)))
    rw [zero_mul]
    convert h using 1;ring
  have pure := pure_moment_guard A tf X ν x0 law yp t0 mass bad (lt_of_le_of_lt monotoneK guard)
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  change 0≤(μ*(1-2*q)-T/y^2)/q at pure
  have sign := (le_div_iff₀ q0).mp pure
  rw [zero_mul] at sign
  have scaled := mul_nonneg sign (sq_nonneg y)
  have id : (μ*(1-2*q)-T/y^2)*y^2=y*(1-y)*μ-T := by
    dsimp [q,p];field_simp [show y≠0 by linarith];ring
  rw [id] at scaled
  exact sub_nonneg.mp scaled
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.b03_tight_pure_price
