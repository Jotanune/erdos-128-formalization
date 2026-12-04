import Main_DensityEndpoint
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem edge_distribution (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w)
    (pos : 0<2*energy A w) :
    ∃ z : V I,capacities z ∧ energy A z=1/4 ∧ 2*energy A w≤form A w z := by
  obtain ⟨i,j,edge,price⟩ := (density_directions A tf w hw pos).2
  let z := capacityPath (atom i) (atom j) (1/2)
  have atomProb (v : I) : capacities (atom v) := ⟨fun k=>by by_cases h : k=v <;> simp [atom,h],by simp [atom]⟩
  have prob : capacities z := path_prob (atomProb i) (atomProb j) (by norm_num) (by norm_num)
  have form_ij : form A (atom i) (atom j)=1 := by rw [atom_row];simpa [row,atom,mul_ite] using edge
  have ze : energy A z=1/4 := by
    have bill := R4Rounding.splitCost A tf.symmetry (atom i) (atom j) (1-1/2) (1/2)
    change energy A z=(1-1/2)^2*energy A (atom i)+(1/2)^2*energy A (atom j)+(1-1/2)*(1/2)*form A (atom i) (atom j) at bill
    rw [atom_cost A i (tf.diagonal i),atom_cost A j (tf.diagonal j),form_ij] at bill
    norm_num at bill;exact bill
  have cross : 2*energy A w≤form A w z := by
    rw [form_symm tf.symmetry w z]
    change _≤form A (fun k=>(1-1/2)*atom i k+1/2*atom j k) w
    rw [form_add_left,atom_row,atom_row]
    linarith only [price]
  exact ⟨z,prob,ze,cross⟩

theorem endpoint_high (A : M I) (tf : R4Sphere.TF A) (c : ℝ) {r : ℝ}
    (ext : DensityCut (Set.Ioi r) c) (w : V I) (hw : capacities w)
    (pos : 0<r) (below : r<1/2) (density : 2*energy A w=r) : w∈lowCutSet A c := by
  obtain ⟨z,prob,ze,cross⟩ := edge_distribution A tf w hw (by rw [density];exact pos)
  rw [density] at cross
  apply limit_from_shore A tf c isOpen_Ioi ext hw prob
  intro t t0 t1
  have span := R4Rounding.splitCost A tf.symmetry w z (1-t) t
  change energy A (capacityPath w z t)=(1-t)^2*energy A w+t^2*energy A z+(1-t)*t*form A w z at span
  have budget := mul_le_mul_of_nonneg_left cross (mul_nonneg (by linarith : 0≤1-t) t0.le)
  change r<2*energy A (capacityPath w z t)
  rw [span,ze,show energy A w=r/2 by linarith]
  nlinarith only [budget,mul_pos (sq_pos_of_pos t0) (sub_pos.mpr below)]

theorem density_cut_bounds (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25)) :
    2*energy A w≤2486/10000 ∨ 3197/10000≤2*energy A w → w∈lowCutSet A (1/25) := by
  have openCut {U : Set ℝ} (openBand : IsOpen U) (given : DensityCut U (1/25))
      (member : 2*energy A w∈U) : w∈lowCutSet A (1/25) := by
    obtain ⟨s,_,bound,_⟩ := minimum_from_split A tf hw (real_density_cut A tf _ openBand given w hw member)
    exact ⟨s,bound⟩
  rintro (a|b)
  · rcases a.lt_or_eq with h|h
    · exact openCut isOpen_Iio low h
    · exact endpoint_low A tf _ low w hw (by norm_num) h
  · rcases b.lt_or_eq with h|h
    · exact openCut isOpen_Ioi high h
    · exact endpoint_high A tf _ high w hw (by norm_num) (by norm_num) h.symm
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.endpoint_high
#print axioms SparseHalfSuite.Cuts.density_cut_bounds

#print axioms SparseHalfSuite.Cuts.edge_distribution
