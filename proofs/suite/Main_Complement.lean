import Main_Median
open Finset R3Spectral
namespace SparseHalfSuite.FormalMedian
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def potential (A : M I) (w f : V I) (L : ℝ) :=
  energy A f-price (row A w) w f/2-(price (row A w) w f)^2/(2*L)

theorem complementary_price (A : M I) (sy : symm A) (w f : V I) :
    energy A f-energy A (fun i=>w i-f i)=price (row A w) w f := by
  have split := R4Rounding.splitCost A sy w f 1 (-1)
  simp only [one_mul,neg_one_mul,one_pow,neg_one_sq,one_mul,←sub_eq_add_neg] at split
  rw [form_symm sy w f] at split
  have p : price (row A w) w f=form A f w-form A w w/2 := by
    unfold price form
    have eq i : row A w i*(f i-w i/2)=f i*row A w i-(w i*row A w i)*(1/2) := by ring
    rw [sum_congr rfl (fun i _=>eq i),sum_sub_distrib,←sum_mul];ring
  change energy A (fun i=>w i-f i)=_ at split
  rw [split,p];unfold energy R4Rounding.cost;ring

theorem cheaper_orientation (A : M I) (sy : symm A) {w f : V I} (hw : capacities w) (hf : f∈halves w)
    (m : ℝ) (positive : 0<radius (row A w) w m) :
    min (energy A f) (energy A (fun i=>w i-f i))≤potential A w f (radius (row A w) w m) := by
  let L := radius (row A w) w m
  let Y := price (row A w) w f
  have bound : |Y|≤L := price_bound hw hf m
  have p : energy A (fun i=>w i-f i)=energy A f-Y := by linarith only [complementary_price A sy w f]
  have dot := mul_le_mul_of_nonneg_left bound (abs_nonneg Y)
  have frac : Y^2/(2*L)≤|Y|/2 := by
    apply (div_le_iff₀ (show 0<2*L by dsimp [L];linarith)).mpr
    nlinarith only [dot,sq_abs Y]
  change min _ _≤energy A f-Y/2-Y^2/(2*L)
  rw [p]
  rcases le_total 0 Y with yp|yn
  · rw [min_eq_right (by linarith)];rw [abs_of_nonneg yp] at frac;linarith
  · rw [min_eq_left (by linarith)];rw [abs_of_nonpos yn] at frac;linarith

theorem variation (A : M I) (sy : symm A) (w f h : V I) (L t : ℝ) (nonzero : L≠0) :
    let D := row A w
    let δ := ∑ i,D i*h i
    potential A w (fun i=>f i+t*h i) L=potential A w f L+
      t*(form A f h-δ/2-price D w f*δ/L)+t^2/2*(form A h h-δ^2/L) := by
  dsimp only
  have split := R4Rounding.splitCost A sy f h 1 t
  simp only [one_mul,one_pow] at split
  have pr : price (row A w) w (fun i=>f i+t*h i)=price (row A w) w f+t*(∑ i,row A w i*h i) := by
    unfold price
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  unfold potential energy;rw [split,pr];unfold R4Rounding.cost
  field_simp;ring

end
end SparseHalfSuite.FormalMedian
#print axioms SparseHalfSuite.FormalMedian.complementary_price
#print axioms SparseHalfSuite.FormalMedian.cheaper_orientation
#print axioms SparseHalfSuite.FormalMedian.variation
