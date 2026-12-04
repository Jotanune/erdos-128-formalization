import Main_ColoredHalves
import Main_ColoredPairs
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- The two proportional-purchase rows at a secondary cut, for every fraction in the allowed interval. -/
theorem proportional_rows (A : M I) (sy : symm A) (X U V : V I)
    (x0 : ∀ i,0≤X i) (u0 : ∀ i,0≤U i) (v0 : ∀ i,0≤V i)
    (law : capacities (fun i=>X i+U i+V i))
    {x a m θ T : ℝ} (mx : ∑ i,X i=x) (ma : ∑ i,U i=a) (mb : ∑ i,V i=m)
    (xp : 0<x) (small : a≤m) (band : x≤4339/10000) (price : 0≤θ ∧ θ≤1/5)
    (bad : T≤beta A (fun i=>X i+U i+V i)) :
    let t := 1/2-x-θ*a
    let ep := energy A X+θ*form A X U+θ^2*energy A U
    let em := (1-θ)^2*energy A U+(1-θ)*form A U V+energy A V
    let lp := form A X V+θ*form A U V
    let lm := -(1-θ)*form A U V-2*energy A V
    0<m ∧ 0≤t ∧ t<m ∧ 0≤(ep-T)*m^2+t*m*lp+t^2*energy A V ∧ 0≤(em-T)*m^2+t*m*lm+t^2*energy A V := by
  classical
  intro t ep em lp lm
  have total := law.2
  simp only [sum_add_distrib,mx,ma,mb] at total
  have a0 : 0≤a := ma ▸ sum_nonneg (fun i _=>u0 i)
  obtain ⟨mp,low,hi⟩ := colored_interval xp a0 small total band price
  change 0≤t at low
  change t<m at hi
  let k := t/m
  obtain ⟨box,quota⟩ := proportional_profile V v0 mb mp ⟨low,hi.le⟩
  have halves := colored_halves X U V (fun i=>k*V i) law x0 u0
    (by rw [mx,ma];exact quota) box ⟨price.1,by linarith [price.2]⟩
  have plus := bad.trans (beta_le law halves.1)
  have minus := bad.trans (beta_le law halves.2)
  have restore : (fun i=>(1-θ)*U i+V i-k*V i)=(fun i=>(1-θ)*U i+(1-k)*V i) := by funext i;ring
  rw [restore] at minus
  obtain ⟨bp,bm⟩ := colored_bills A sy X U V θ k
  rw [bp] at plus;rw [bm] at minus
  have scale (base line : ℝ) (cost : T≤base+k*line+k^2*energy A V) :
      0≤(base-T)*m^2+t*m*line+t^2*energy A V := by
    have pay := mul_le_mul_of_nonneg_right cost (sq_nonneg m)
    have e : (base+k*line+k^2*energy A V)*m^2=base*m^2+t*m*line+t^2*energy A V := by
      dsimp [k];field_simp;ring
    rw [e] at pay;linarith
  exact ⟨mp,low,hi,scale ep lp plus,scale em lm minus⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.proportional_rows
