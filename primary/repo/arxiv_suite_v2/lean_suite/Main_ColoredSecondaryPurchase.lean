import Main_ColoredSecondaryPrices
import Main_ColoredCubicRows
import Main_ColoredProportional
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem secondary_partition (w : V I) (S U V : Finset I) (parts : U∪V=Sᶜ) (dis : Disjoint U V) :
    (fun i=>shore w S i+shore w U i+shore w V i)=w := by
  funext i
  have membership : i∈U∨i∈V ↔ i∉S:=by rw [←mem_union,parts,mem_compl]
  by_cases a:i∈U
  · have s:=membership.mp (Or.inl a)
    have v:i∉V:=fun h=>disjoint_left.mp dis a h
    simp [shore,a,s,v]
  · by_cases b:i∈V
    · simp [shore,membership.mp (Or.inr b),a,b]
    · have h:i∈S:=by by_contra no;exact (membership.mpr no).elim a b
      simp [shore,h,a,b]

theorem secondary_purchase_rows (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S U V H : Finset I)
    (parts : U∪V=Sᶜ) (dis : Disjoint U V) (smaller : value w U≤value w V)
    (pos : 0<value w S) (band : value w S≤4339/10000) {θ T : ℝ} (price : 0≤θ ∧ θ≤1/5)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) (bad : T≤beta A w)
    (center other : Bool) : 0≤average (sample w 4) (secondarySample A S U V H θ T center other) := by
  have full:=secondary_partition w S U V parts dis
  have law : capacities (fun i=>shore w S i+shore w U i+shore w V i):=by rw [full];exact hw
  have fail : T≤beta A (fun i=>shore w S i+shore w U i+shore w V i):=by rwa [full]
  have sum (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have prop:=proportional_rows A tf.symmetry _ _ _ (shore_nonneg hw S) (shore_nonneg hw U)
    (shore_nonneg hw V) law (sum S) (sum U) (sum V) pos smaller band price fail
  have cub:=cubic_rows A tf _ _ _ (shore_nonneg hw S) (shore_nonneg hw U) (shore_nonneg hw V) law
    (sum S) (sum U) (sum V) pos smaller band price bi tri fail
  have mark : 0≤value w H:=sum_nonneg fun i _=>hw.1 i
  rw [secondary_sample_mean A tf.symmetry w hw]
  cases center <;> cases other <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  · exact prop.2.2.2.1
  · exact prop.2.2.2.2
  · exact mul_nonneg cub.1 mark
  · exact mul_nonneg cub.2 mark
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.secondary_partition
#print axioms SparseHalfSuite.ColoredCuts.secondary_purchase_rows
