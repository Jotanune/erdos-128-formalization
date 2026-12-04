import Main_DensityDirections
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def lowCutSet (A : M I) (c : ℝ) : Set (V I) := {w | ∃ S : Finset I,insideCost A w S≤c}

theorem closed_low_cut (A : M I) (c : ℝ) : IsClosed (lowCutSet A c) := by
  have work (S : Finset I) : Continuous (fun w : V I=>insideCost A w S) := by
    have comp (U : Finset I) : Continuous (fun w : V I=>shore w U) := by
      apply continuous_pi;intro i;by_cases m : i∈U <;> simp [shore,m,continuous_apply,continuous_const]
    have en : Continuous (energy A) := by unfold energy R4Rounding.cost form row;fun_prop
    exact (en.comp (comp S)).add (en.comp (comp Sᶜ))
  have eq : lowCutSet A c=⋃ S : Finset I,{w : V I|insideCost A w S≤c} := by ext;simp [lowCutSet]
  rw [eq];exact isClosed_iUnion_of_finite (fun S=>isClosed_le (work S) continuous_const)

def capacityPath (w z : V I) (t : ℝ) (i : I) := (1-t)*w i+t*z i

omit [DecidableEq I] in
theorem path_prob {w z : V I} (hw : capacities w) (hz : capacities z) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    capacities (capacityPath w z t) := by
  exact ⟨fun i=>add_nonneg (mul_nonneg (sub_nonneg.mpr t1) (hw.1 i)) (mul_nonneg t0 (hz.1 i)),by
    simp [capacityPath,sum_add_distrib,←mul_sum,hw.2,hz.2]⟩

theorem limit_from_shore (A : M I) (tf : R4Sphere.TF A) (c : ℝ) {guard : Set ℝ}
    (isOpen : IsOpen guard) (ext : DensityCut guard c)
    {w z : V I} (hw : capacities w) (hz : capacities z)
    (enters : ∀ t : ℝ,0<t → t<1 → 2*energy A (capacityPath w z t)∈guard) :
    w∈lowCutSet A c := by
  have cont : Continuous (capacityPath w z) := by unfold capacityPath;fun_prop
  have subset : Set.Ioo (0:ℝ) 1 ⊆ (capacityPath w z) ⁻¹' lowCutSet A c := by
    intro t ht
    have prob := path_prob hw hz ht.1.le ht.2.le
    have split := real_density_cut A tf c isOpen ext _ prob (enters t ht.1 ht.2)
    obtain ⟨S,_,cut,_⟩ := minimum_from_split A tf prob split
    exact ⟨S,cut⟩
  have shut := closure_minimal subset ((closed_low_cut A c).preimage cont)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at shut
  have atZero := shut (show (0:ℝ)∈Set.Icc 0 1 by constructor <;> norm_num)
  change capacityPath w z 0∈lowCutSet A c at atZero
  rwa [show capacityPath w z 0=w by funext i;simp [capacityPath]] at atZero

theorem endpoint_low (A : M I) (tf : R4Sphere.TF A) (c : ℝ) {r : ℝ}
    (ext : DensityCut (Set.Iio r) c) (w : V I) (hw : capacities w)
    (pos : 0<r) (density : 2*energy A w=r) : w∈lowCutSet A c := by
  obtain ⟨v,hv⟩ := (density_directions A tf w hw (by rw [density];exact pos)).1
  have prob : capacities (atom v) := ⟨fun i=>by by_cases h : i=v <;> simp [atom,h],by simp [atom]⟩
  apply limit_from_shore A tf c isOpen_Iio ext hw prob
  intro t t0 t1
  have span := R4Rounding.splitCost A tf.symmetry w (atom v) (1-t) t
  change energy A (capacityPath w (atom v) t)=_ at span
  have az : R4Rounding.cost A (atom v)=0 := atom_cost A v (tf.diagonal v)
  rw [az,mul_zero,add_zero,form_symm tf.symmetry w _,atom_row] at span
  have budget := mul_le_mul_of_nonneg_left (hv.trans_eq density) (mul_nonneg (by linarith : 0≤1-t) t0.le)
  change 2*energy A (capacityPath w (atom v) t)<r
  rw [span]
  change 2*( (1-t)^2*energy A w+(1-t)*t*row A w v)<r
  rw [show energy A w=r/2 by linarith]
  nlinarith only [budget,mul_pos (sq_pos_of_pos t0) pos]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.closed_low_cut
#print axioms SparseHalfSuite.Cuts.path_prob
#print axioms SparseHalfSuite.Cuts.limit_from_shore
#print axioms SparseHalfSuite.Cuts.endpoint_low
