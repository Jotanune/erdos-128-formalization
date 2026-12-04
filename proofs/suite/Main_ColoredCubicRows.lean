import Main_CubicPurchase
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I]

theorem cubic_rows (A : M I) (tf : R4Sphere.TF A) (X U V : I→ℝ)
    (x0 : ∀ i,0≤X i) (u0 : ∀ i,0≤U i) (v0 : ∀ i,0≤V i)
    (law : capacities (fun i=>X i+U i+V i))
    {x a m θ T : ℝ} (mx : ∑ i,X i=x) (ma : ∑ i,U i=a) (mb : ∑ i,V i=m)
    (xp : 0<x) (small : a≤m) (band : x≤4339/10000) (price : 0≤θ ∧ θ≤1/5)
    (bisection : DiscreteParts 2 (1/16)) (trisection : DiscreteParts 3 (1/36))
    (bad : T≤beta A (fun i=>X i+U i+V i)) :
    let t := 1/2-x-θ*a
    let ep := energy A X+θ*form A X U+θ^2*energy A U
    let em := (1-θ)^2*energy A U+(1-θ)*form A U V+energy A V
    let lp := form A X V+θ*form A U V
    let lm := -(1-θ)*form A U V-2*energy A V
    0≤(ep-T)*m+t*lp+(163/500)*t^3 ∧ 0≤(em-T)*m+t*lm+(163/500)*t^3 := by
  intro t ep em lp lm
  have total := law.2
  simp only [sum_add_distrib,mx,ma,mb] at total
  have a0 : 0≤a := ma ▸ sum_nonneg (fun i _=>u0 i)
  obtain ⟨mp,low,hi⟩ := colored_interval xp a0 small total band price
  obtain ⟨Ω,fin,π,g,prob,box,quota,center,bill⟩ := shore_law A tf V v0 mb mp ⟨low,hi.le⟩ bisection trisection
  letI : Fintype Ω := fin
  exact centered_purchase_rows A tf.symmetry X U V x0 u0 law π prob g mp ⟨price.1,by linarith [price.2]⟩
    (by rw [mx,ma]) box quota center bill bad
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.cubic_rows
