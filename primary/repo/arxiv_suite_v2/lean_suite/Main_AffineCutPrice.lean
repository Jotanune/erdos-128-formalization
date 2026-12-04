import Main_AffineCutScalar
import Main_ForestPureMoment
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.AffineResidual
noncomputable section

theorem scalar_price {t x : ℝ} (t0 : 0≤t) (t1 : t≤1) (low : 1/3≤x) :
    x*(K t+cutEnvelope x)≤price t ∧ (t<1 → x*(K t+cutEnvelope x)<price t) := by
  by_cases mid : x≤3/8
  · rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope]
    have cubic:=mul_nonneg (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr mid))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    let e := (3/2:ℝ)*x^2-5/4*x+9/32
    have h0 : 0≤price 0-x*(K 0+e)-1/10000 := by unfold price K e;nlinarith only [cubic,mid,low]
    have h1 : 0≤price 1-x*(K 1+e)-1/10000 := by unfold price K e;nlinarith only [cubic,mid,low]
    have h:=interpolate t0 t1 h0 h1
    unfold price K e at *
    constructor <;> first | nlinarith only [h] | intro _;nlinarith only [h]
  · rw [cutEnvelope,if_neg mid]
    have id : price t - x*(K t+x*(1/2-x)/2) =
        (x-2/5)^2*(x/2+3/20)+(x-3/8)*(1/25-K t) := by unfold price K;ring
    have first:=mul_nonneg (sq_nonneg (x-2/5)) (show 0≤x/2+3/20 by linarith)
    have k1 : K t≤1/25 := by unfold K;linarith
    have h:=mul_nonneg (show 0≤x-3/8 by linarith) (sub_nonneg.mpr k1)
    constructor
    · nlinarith only [id,first,h]
    · intro before
      have strict:=mul_pos (show 0<x-3/8 by linarith) (show 0<1/25-K t by unfold K;linarith)
      nlinarith only [id,first,strict]

/-- Force the high-degree branch of the one-site purchase on the same shore law. -/
theorem shore_price {I : Type} [Fintype I] [DecidableEq I] (A : R3Spectral.M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y t : ℝ} (t0 : 0≤t) (t1 : t≤1) (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (bad : price t≤beta A (fun i=>X i+y*ν i)) (cap : energy A ν≤M t) :
    price t≤y*(1-y)*energy A ν := by
  have pos : 0≤price t := by unfold price K;linarith
  have pure := pure_moment_guard A tf X ν x0 law yp pos mass bad (pure_guard t0 t1 cap)
  let q:=1-1/(2*y)
  have q0 : 0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  change 0≤(energy A ν*(1-2*q)-price t/y^2)/q at pure
  have sign:=(le_div_iff₀ q0).mp pure;rw [zero_mul] at sign
  have scaled:=mul_nonneg sign (sq_nonneg y)
  have id : (energy A ν*(1-2*q)-price t/y^2)*y^2=y*(1-y)*energy A ν-price t := by
    dsimp [q];field_simp [show y≠0 by linarith];ring
  rw [id] at scaled;exact sub_nonneg.mp scaled
end
end SparseHalfSuite.Cuts.AffineResidual
#print axioms SparseHalfSuite.Cuts.AffineResidual.scalar_price
#print axioms SparseHalfSuite.Cuts.AffineResidual.shore_price

