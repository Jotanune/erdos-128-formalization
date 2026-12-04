import Main_SitePurchases
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def priceBill (μ e a b : ℝ) := b^2*(μ-e)+a*b*e
def exteriorBill (μ e z total a b : ℝ) := priceBill μ e a b+a*z+b*(total-z)

/-- Complementary purchases on the same neighborhood and its residual.
Both costs use the same local neighbor price and residual energy. -/
theorem paired_profiles (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (x0 : ∀ i,0≤X i)
    (law : capacities ν) {y T : ℝ} (yp : 0<y) (mass : ∑ i,X i=1-y)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (v : I) (a b : ℝ)
    (a0 : 0≤a) (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1) :
    let n := neighborMass A ν v
    let d := ∑ i,n i
    let μ := energy A ν
    let e := form A n ν
    let z := form A n X/y
    let total := form A ν X/y
    a*d+b*(1-d)=1/(2*y) →
      T/y^2≤priceBill μ e a b ∧ (T-energy A X)/y^2≤exteriorBill μ e z total (1-a) (1-b) := by
  let n := neighborMass A ν v
  let r i := ν i-n i
  let d := ∑ i,n i
  let g (c k : ℝ) i := c*n i+k*r i
  have split : (fun i=>1*n i+1*r i)=ν := by funext i;dsimp [r];ring
  have nBox i : 0≤n i ∧ n i≤ν i := by
    rcases tf.entries v i with h|h <;> simp [n,neighborMass,h,law.1 i]
  have r0 i : 0≤r i := sub_nonneg.mpr (nBox i).2
  have box {c k : ℝ} (hc : 0≤c) (c1 : c≤1) (hk : 0≤k) (k1 : k≤1) (i : I) :
      0≤g c k i ∧ g c k i≤ν i := by
    refine ⟨add_nonneg (mul_nonneg hc (nBox i).1) (mul_nonneg hk (r0 i)),?_⟩
    have := add_le_add (mul_le_of_le_one_left (nBox i).1 c1) (mul_le_of_le_one_left (r0 i) k1)
    change c*n i+k*r i≤ν i;dsimp [r] at this;linarith
  have sumR : (∑ i,r i)=1-d := by simp only [r,sum_sub_distrib,law.2,d]
  have quota (c k : ℝ) : (∑ i,g c k i)=c*d+k*(1-d) := by simp [g,sum_add_distrib,←mul_sum,sumR,d]
  obtain ⟨rest,cross⟩ := residual_energy A tf ν v
  change energy A r=energy A ν-form A n ν at rest
  change form A n r=form A n ν at cross
  have cost (c k : ℝ) : energy A (g c k)=priceBill (energy A ν) (form A n ν) c k := by
    have bill := R4Rounding.splitCost A tf.symmetry n r c k
    change energy A (g c k)=c^2*energy A n+k^2*energy A r+c*k*form A n r at bill
    rw [show energy A n=0 from neighbor_zero A tf ν v,rest,cross] at bill
    simpa [priceBill] using bill
  have field (c k : ℝ) : form A (g c k) X/y=c*(form A n X/y)+k*(form A ν X/y-form A n X/y) := by
    have add := form_add_left A n r X 1 1
    rw [split] at add
    change form A (fun i=>c*n i+k*r i) X/y=_
    rw [form_add_left]
    have good : form A r X=form A ν X-form A n X := by linarith only [add]
    rw [good];ring
  dsimp only
  intro chosen
  change a*d+b*(1-d)=1/(2*y) at chosen
  have buy := (physical_quota A tf.symmetry X ν x0 law yp mass bad (g a b) (box a0 a1 b0 b1)).1 ((quota _ _).trans chosen)
  have size : (∑ i,g (1-a) (1-b) i)=1-1/(2*y) := by rw [quota,←chosen];ring
  have other := (physical_quota A tf.symmetry X ν x0 law yp mass bad (g (1-a) (1-b))
    (box (by linarith) (by linarith) (by linarith) (by linarith))).2 size
  rw [cost] at buy other
  rw [field] at other
  exact ⟨buy,by unfold exteriorBill;linarith only [other]⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.paired_profiles
