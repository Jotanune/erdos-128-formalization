import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pure_moment_guard (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {y T : ℝ} (yp : 1/2<y)
    (t0 : 0≤T) (mass : ∑ i,X i=1-y) (bad : T≤beta A (fun i=>X i+y*ν i))
    (guard : let μ := energy A ν; μ-4*T+(4*T+μ)^2/(1+4*T)<(2*μ)^2) :
    let p := 1/(2*y)
    let q := 1-p
    let μ := energy A ν
    0≤(μ*(1-2*q)-T/y^2)/q := by
  dsimp only at guard ⊢
  let μ := energy A ν
  let d := row A ν
  let e := neighborField A ν d
  let p := 1/(2*y)
  let q := 1-p
  have y0 : 0<y := by linarith
  have q0 : 0<q := by dsimp [q,p];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
  let s := (μ-((4*T))*p^2)/q
  have es := neighbor_expectation A tf.symmetry ν d
  have mean : (∑ i,ν i*d i)=2*μ := by dsimp [μ,energy,R4Rounding.cost,form,d];ring
  have balance : (∑ i,ν i*(e i-(d i)^2+2*μ*d i))=(2*μ)^2 := by
    have expand (i : I) : ν i*(e i-(d i)^2+2*μ*d i)=ν i*e i-ν i*d i*d i+2*μ*(ν i*d i) := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,mean]
    change (∑ i,ν i*e i)=(∑ i,ν i*d i*d i) at es
    rw [es];ring
  have main : 2*μ≤s := by
    by_contra! less
    have strict (i : I) : e i-(d i)^2+2*μ*d i<(2*μ)^2 := by
      have pay := physical_site A tf X ν x0 law yp mass bad i
      by_cases low : d i≤q
      · have rowbound := (pay.1 low).1
        change e i≤μ-4*T*(1-d i)^2 at rowbound
        have denom : 0<1+4*T := by linarith
        have maxBound := (div_lt_iff₀ denom).mp (show (4*T+μ)^2/(1+4*T)<(2*μ)^2-(μ-4*T) by linarith only [guard])
        apply (lt_of_mul_lt_mul_left (a:=1+4*T) _ denom.le)
        nlinarith only [maxBound,sq_nonneg ((1+4*T)*d i-(μ+4*T)),
          mul_le_mul_of_nonneg_left rowbound denom.le]
      · have rowbound := (pay.2 (le_of_not_ge low)).1
        have h : e i≤d i*s := by
          change e i≤d i*(μ-4*T*p^2)/q at rowbound
          calc _≤_ := rowbound
               _=d i*s := by dsimp [s];ring
        have gap := mul_lt_mul_of_pos_left less (by linarith : 0<d i)
        nlinarith only [h,gap,sq_nonneg (d i-2*μ)]
    obtain ⟨i,hi⟩ : ∃ i,0<ν i := by
      by_contra! all
      have := sum_nonpos (s:=univ) (fun i _=>all i)
      linarith only [this,law.2]
    have contradiction := sum_lt_sum (s:=univ)
      (fun i _=>mul_le_mul_of_nonneg_left (strict i).le (law.1 i))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (strict i) hi⟩
    rw [balance,←sum_mul,law.2,one_mul] at contradiction
    exact (lt_irrefl _ contradiction)
  have inequality := (le_div_iff₀ q0).mp main
  have rescale : 4*T*p^2=T/y^2 := by dsimp [p];field_simp;ring
  rw [rescale] at inequality
  exact div_nonneg (by nlinarith only [inequality]) q0.le
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pure_moment_guard
