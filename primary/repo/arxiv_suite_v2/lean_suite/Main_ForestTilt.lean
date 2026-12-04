import Main_DensityBoundary
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cut_after_mixing (A : M I) (tf : R4Sphere.TF A) (w z : V I) (hw : capacities w) (hz : capacities z)
    (S : Finset I) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    (1-t)^2*insideCost A w S ≤ insideCost A (capacityPath w z t) S := by
  have nn i j : 0≤A i j := by rcases tf.entries i j with v|v <;> simp [v]
  have side (U : Finset I) :
      (1-t)^2*energy A (shore w U)≤energy A (shore (capacityPath w z t) U) := by
    have bill := R4Rounding.costScale A (shore w U) (1-t)
    change energy A (fun i=>(1-t)*shore w U i)=_ at bill
    rw [←bill]
    exact energy_mono nn (fun i=>mul_nonneg (sub_nonneg.mpr t1) (shore_nonneg hw _ i))
      (fun i=>by by_cases mem : i∈U <;> simp [shore,mem,capacityPath,mul_nonneg t0 (hz.1 i)])
  unfold insideCost;rw [mul_add];exact add_le_add (side S) (side Sᶜ)

theorem tilted_density (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w)
    (bcl : DensityCut (Set.Ioi (3197/10000)) (1/25)) {i t : ℝ} (t0 : 0≤t) (t1 : t<1)
    (minimum : ∀ S, i ≤ insideCost A w S) (expensive : 1/25<(1-t)^2*i) :
    2*(1-t^2)*energy A w+t^2/2<3197/10000 := by
  have rho : 0<2*energy A w := by
    have i0 := minimum ∅
    have eq : insideCost A w ∅=energy A w := by simp [insideCost,shore,energy,R4Rounding.cost,form,row]
    rw [eq] at i0
    by_contra! h
    have mult := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-t)) (show i≤0 by linarith)
    linarith
  obtain ⟨z,hz,ze,cross⟩ := edge_distribution A tf w hw rho
  let v := capacityPath w z t
  have hv := path_prob hw hz t0 t1.le
  have cheap : 2*energy A v<3197/10000 := by
    by_contra! h
    have possible : v∈lowCutSet A (1/25) := by
      rcases h.lt_or_eq with above|atEdge
      · obtain ⟨S,_,cut,_⟩ := minimum_from_split A tf hv (real_density_cut A tf _ isOpen_Ioi bcl v hv above)
        exact ⟨S,cut⟩
      · exact endpoint_high A tf _ bcl v hv (by norm_num) (by norm_num) atEdge.symm
    obtain ⟨S,paid⟩ := possible
    have compare := cut_after_mixing A tf w z hw hz S t0 t1.le
    have base := mul_le_mul_of_nonneg_left (minimum S) (sq_nonneg (1-t))
    change _ ≤ insideCost A v S at compare
    linarith only [base,compare,paid,expensive]
  have bill := R4Rounding.splitCost A tf.symmetry w z (1-t) t
  change energy A v=(1-t)^2*energy A w+t^2*energy A z+(1-t)*t*form A w z at bill
  rw [ze] at bill
  have guard := mul_le_mul_of_nonneg_left cross (mul_nonneg (sub_nonneg.mpr t1.le) t0)
  nlinarith only [cheap,bill,guard]

theorem tilted_cap (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w)
    (bcl : DensityCut (Set.Ioi (3197/10000)) (1/25)) {i : ℝ} (minimum : ∀ S,i ≤ insideCost A w S)
    (expensive : (1/25)/(1-1/42)^2 < i) :
    energy A w<((3197/10000)-(1/42)^2/2)/(2*(1-(1/42)^2)) := by
  have h := tilted_density A tf w hw bcl (t:=1/42) (by norm_num) (by norm_num) minimum (by linarith only [expensive])
  linarith only [h]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cut_after_mixing
#print axioms SparseHalfSuite.Cuts.tilted_density
#print axioms SparseHalfSuite.Cuts.tilted_cap
