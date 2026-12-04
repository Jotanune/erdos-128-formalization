import Main_DensityFusionCut

open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def isolatedExtension (A : M I) : M (Unit⊕I)
  | .inr i,.inr j=> A i j
  | _,_ => 0

omit [Fintype I] [DecidableEq I] in
theorem isolated_tf (A : M I) (tf : R4Sphere.TF A) : R4Sphere.TF (isolatedExtension A) := by
  constructor
  · intro i j;cases i <;> cases j <;> simp only [isolatedExtension]; exact tf.symmetry _ _
  · intro i j;cases i <;> cases j <;> simp [isolatedExtension,tf.entries]
  · intro i;cases i <;> simp [isolatedExtension,tf.diagonal]
  · intro i j k;cases i <;> cases j <;> cases k <;> simp [isolatedExtension,tf.triangle]

omit [DecidableEq I] in
theorem isolated_energy (A : M I) (f : V (Unit⊕I)) :
    energy (isolatedExtension A) f=energy A (fun i=>f (.inr i)) := by
  unfold energy R4Rounding.cost form row
  simp [Fintype.sum_sum_type,isolatedExtension]

/-- Dilution by an isolated site reaches the low-density endpoint exactly.
Restrict the actual cut back to the original graph and undo the scaling. -/
theorem diluted_cut (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (density : 1243/10000≤energy A w) :
    ∃ S : Finset I,insideCost A w S≤cap true (energy A w) := by
  classical
  let p := energy A w
  have pp : 0<p := by dsimp [p];linarith
  let b := Real.sqrt ((1243/10000)/p)
  have bn : 0≤b := Real.sqrt_nonneg _
  have b2 : b^2=(1243/10000)/p := Real.sq_sqrt (by positivity)
  have b1 : b≤1 := by
    have le : (1243/10000)/p≤1 := (div_le_one pp).mpr density
    nlinarith only [b2,le,sq_nonneg (b-1)]
  have scale : b^2*p=1243/10000 := by rw [b2];field_simp;ring
  let v : V (Unit⊕I) := Sum.elim (fun _=>1-b) (fun i=>b*w i)
  have law : capacities v := by
    refine ⟨?_,?_⟩
    · intro q;cases q with
      | inl u=>exact sub_nonneg.mpr b1
      | inr i=>exact mul_nonneg bn (hw.1 i)
    · rw [Fintype.sum_sum_type];simp [v,←mul_sum,hw.2]
  have pb : energy (isolatedExtension A) v=1243/10000 := by
    rw [isolated_energy]
    change energy A (fun i=>b*w i)=_
    exact (R4Rounding.costScale A w b).trans scale
  obtain ⟨U,cheap⟩:=low_density_shore _ (isolated_tf A tf) law low pb.le
  let S := univ.filter (fun i : I=>Sum.inr i∈U)
  have first : (fun i : I=>shore v U (.inr i))=(fun i=>b*shore w S i) := by
    funext i;by_cases hi : Sum.inr i∈U <;> simp [shore,S,v,hi]
  have second : (fun i : I=>shore v Uᶜ (.inr i))=(fun i=>b*shore w Sᶜ i) := by
    funext i;by_cases hi : Sum.inr i∈U <;> simp [shore,S,v,hi]
  have bill : b^2*insideCost A w S≤1/25 := by
    unfold insideCost at cheap ⊢
    rw [isolated_energy,isolated_energy,first,second] at cheap
    change R4Rounding.cost A (fun i=>b*shore w S i)+R4Rounding.cost A (fun i=>b*shore w Sᶜ i)≤1/25 at cheap
    rw [R4Rounding.costScale,R4Rounding.costScale] at cheap
    simpa only [mul_add,energy] using cheap
  have lifted := mul_le_mul_of_nonneg_right bill pp.le
  change b^2*insideCost A w S*p≤1/25*p at lifted
  rw [show b^2*insideCost A w S*p=insideCost A w S*(b^2*p) by ring,scale] at lifted
  refine ⟨S,?_⟩
  change insideCost A w S≤400*p/1243
  linarith only [lifted]
end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.isolated_tf
#print axioms SparseHalfSuite.DensityWindow.isolated_energy
#print axioms SparseHalfSuite.DensityWindow.diluted_cut
