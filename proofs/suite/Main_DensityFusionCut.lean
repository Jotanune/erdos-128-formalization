import Main_DensityEndpoint
import Main_CheapCuts
import Main_DensityBernstein

open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The lower endpoint belongs to the closed real-weight cut region. -/
theorem low_density_shore (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (density : energy A w≤1243/10000) :
    ∃ S : Finset I,insideCost A w S≤1/25 := by
  by_cases edge : 2*energy A w=2486/10000
  · exact endpoint_low A tf _ low w hw (by norm_num) edge
  · have guard : 2*R4Rounding.cost A w ∈ Set.Iio (2486/10000:ℝ) := by
      change 2*energy A w < 2486/10000
      exact lt_of_le_of_ne (by linarith only [density]) edge
    obtain ⟨S,_,cut,_⟩:=minimum_from_split A tf hw (real_density_cut A tf _ isOpen_Iio low w hw guard)
    exact ⟨S,cut⟩

/-- The cut lottery is strictly below 23/1000 for every shore imbalance.
The positive remainder after completing the square is 6071. -/
theorem low_density_from_shore (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (S : Finset I) (cheap : insideCost A w S≤1/25) (density : energy A w≤1243/10000) :
    beta A w<T := by
  classical
  have oriented (U : Finset I) (budget : insideCost A w U≤1/25) (small : (∑ i,shore w U i)≤1/2) :
      beta A w<T := by
    let x := ∑ i,shore w U i
    let m := 2*(1/2-x)
    have m0 : 0≤m := by dsimp [m,x];linarith
    have split : (fun i=>shore w Uᶜ i+shore w U i)=w := by simpa [add_comm] using shore_decomposition w U
    have mass := congrArg (fun v : V I=>∑ i,v i) split
    change (∑ i,(shore w Uᶜ i+shore w U i))=∑ i,w i at mass
    rw [sum_add_distrib,hw.2] at mass
    have left : (∑ i,shore w Uᶜ i)=(1+m)/2 := by dsimp [m,x];linarith only [mass]
    have right : (∑ i,shore w U i)=(1-m)/2 := by dsimp [m,x];ring
    have pay := (lottery A tf.symmetry (shore w Uᶜ) (shore w U) m m0 (shore_nonneg hw _) (shore_nonneg hw _) left right).2.2.2
    rw [split] at pay
    apply pay.trans_lt
    apply (div_lt_iff₀ (by positivity : 0<2*(1+m)^2)).mpr
    change energy A (shore w U)+energy A (shore w Uᶜ)≤1/25 at budget
    unfold T
    nlinarith only [budget,mul_le_mul_of_nonneg_left density m0,sq_nonneg (920*m-323)]
  by_cases small : (∑ i,shore w S i)≤1/2
  · exact oriented S cheap small
  · apply oriented Sᶜ (by simpa [insideCost,add_comm] using cheap)
    have mass := sum_congr (s₁:=univ) rfl (fun i _=>congrFun (shore_decomposition w S) i)
    simp only [sum_add_distrib,hw.2] at mass
    linarith

theorem low_density_half (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (density : energy A w≤1243/10000) :
    beta A w<T := by
  obtain ⟨S,cheap⟩:=low_density_shore A tf hw low density
  exact low_density_from_shore A tf hw S cheap density

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.low_density_from_shore
#print axioms SparseHalfSuite.DensityWindow.low_density_shore
#print axioms SparseHalfSuite.DensityWindow.low_density_half
