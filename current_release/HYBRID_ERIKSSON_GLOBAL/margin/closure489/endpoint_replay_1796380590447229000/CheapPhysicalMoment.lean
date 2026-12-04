import CheapMomentStability
import Main_ForestPureMoment
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem max_shift_at_site {t m d e g : ℝ} (pos : 0<1+4*t)
    (pay : e≤m-4*t*(1-d)^2)
    (gap : m-4*t+(4*t+m)^2/(1+4*t)≤(2*m)^2-g) :
    e-d^2+2*m*d≤(2*m)^2-g := by
  have high := (div_le_iff₀ pos).mp (show (4*t+m)^2/(1+4*t)≤(2*m)^2-g-(m-4*t) by linarith only [gap])
  apply le_of_mul_le_mul_left (a:=1+4*t) _ pos
  nlinarith only [high,sq_nonneg ((1+4*t)*d-(m+4*t)),mul_le_mul_of_nonneg_left pay pos.le]

theorem near_cheap_site_law (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y : ℝ} (yp : 1/2<y)
    (mass : ∑ i,X i=1-y) (bad : 23999999/1000000000≤beta A (fun i=>X i+y*ν i))
    (cap : energy A ν≤203/2000) :
    let T:ℝ:=23999999/1000000000
    let d:=row A ν
    let μ:=energy A ν
    let p:=1/(2*y)
    let q:=1-p
    let σ:=(μ-4*T*p^2)/q-2*μ
    0≤σ ∧ (∑ i,ν i*(if d i≤q then 119/1000000 else (d i-2*μ)^2))≤(2*μ)*σ := by
  intro T d μ p q σ
  have t0 : 0≤T := by norm_num [T]
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  have gap := CheapCutTwoRoots.low_gap (M:=(203/2000:ℝ)) t0 cap (by norm_num [T]) (119/1000000) (by norm_num [T])
  change μ-4*T+(4*T+μ)^2/(1+4*T)≤(2*μ)^2-119/1000000 at gap
  have non := pure_moment_guard A tf X ν x0 law yp t0 mass bad (by linarith only [gap])
  change 0≤(μ*(1-2*q)-T/y^2)/q at non
  have id : σ=(μ*(1-2*q)-T/y^2)/q := by
    have once : 4*T*p^2=T/y^2 := by dsimp [p];field_simp [y0.ne'];ring
    dsimp only [σ];rw [once];field_simp [q0.ne'];ring
  have σ0 : 0≤σ := id ▸ non
  refine ⟨σ0,?_⟩
  let e:=neighborField A ν d
  have es:=neighbor_expectation A tf.symmetry ν d
  have mean : (∑ i,ν i*d i)=2*μ := by dsimp [μ,energy,R4Rounding.cost,form,d];ring
  have balance : (∑ i,ν i*(e i-(d i)^2+2*μ*d i))=(2*μ)^2 := by
    have expand (i : I) : ν i*(e i-(d i)^2+2*μ*d i)=ν i*e i-ν i*d i*d i+2*μ*(ν i*d i) := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,mean]
    change (∑ i,ν i*e i)=(∑ i,ν i*d i*d i) at es
    rw [es];ring
  have nn (i) : 0≤d i := by
    apply sum_nonneg;intro j _
    apply mul_nonneg _ (law.1 j)
    rcases tf.entries i j with z|z <;> simp [z]
  apply CheapCutTwoRoots.moment_budget ν d (fun i=>e i-d i^2+2*μ*d i) q (2*μ) (119/1000000) σ law.1 law.2 mean balance σ0 nn
  · intro i h
    have pay := ((physical_site A tf X ν x0 law yp mass bad i).1 h).1
    change e i≤μ-4*T*(1-d i)^2 at pay
    have pos : 0<1+4*T := by linarith
    exact max_shift_at_site pos pay gap
  · intro i h
    have pay := ((physical_site A tf X ν x0 law yp mass bad i).2 h.le).1
    change e i≤d i*(μ-4*T*p^2)/q at pay
    rw [mul_div_assoc] at pay
    dsimp only [σ]
    nlinarith only [pay]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.near_cheap_site_law

