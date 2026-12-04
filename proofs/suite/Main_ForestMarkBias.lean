import Main_ForestDegreeReference
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem marked_sign_mean (π : V X) (p : capacities π) (f : X→Bool) :
    average π (fun b=>signedBit (f b))=2*average π (fun b=>bit (f b))-1 := by
  have eq : (fun b=>signedBit (f b))=(fun b=>2*bit (f b))-(fun _ : X=>(1:ℝ)) := rfl
  rw [eq,map_sub,avg_scale,avg_constant π p]

theorem marked_absolute_cap (π : V X) (p : capacities π) (f : X→Bool) :
    |average π (fun i=>signedBit (f i))|≤1 := by
  have upper := average_cap π p (fun i=>signedBit (f i)) 1 (fun i _=>by cases h : f i <;> norm_num [signedBit,bit,h])
  have lower := average_cap π p (fun i=> -signedBit (f i)) 1 (fun i _=>by cases h : f i <;> norm_num [signedBit,bit,h])
  change average π (-(fun i=>signedBit (f i)))≤1 at lower
  rw [map_neg] at lower
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

theorem marked_bias_denominator (π : V X) (p : capacities π) (ν d : V Y) (R : X→Y→Bool) {r : ℝ} (rp : 0<r) :
    let W j := average π (fun i=>bit (R i j))
    average (degreeLaw ν d r) (fun j=>|average π (fun i=>signedBit (R i j))|)=
    average ν (fun j=>d j*|2*W j-1|)/r := by
  intro W
  simp_rw [marked_sign_mean π p]
  apply (eq_div_iff rp.ne').mpr
  change (∑ j,(ν j*d j/r)*|2*W j-1|)*r=∑ j,ν j*(d j*|2*W j-1|)
  rw [sum_mul];apply sum_congr rfl;intro j _;field_simp;ring

theorem projection_average (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν) (R : X→Y→Bool) :
    let m i := average ν (fun j=>signedBit (R i j))
    let L := average π (fun i=>average ν (fun j=>bit (R i j)))
    average π m=2*L-1 := by
  intro m L
  have eq : m=(fun i=>2*average ν (fun j=>bit (R i j)))-(fun _ : X=>(1:ℝ)) :=
    funext (fun i=>marked_sign_mean ν v (R i))
  rw [eq,map_sub,avg_scale,avg_constant π p]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.marked_sign_mean
#print axioms SparseHalfSuite.Cuts.marked_absolute_cap
#print axioms SparseHalfSuite.Cuts.marked_bias_denominator
#print axioms SparseHalfSuite.Cuts.projection_average
