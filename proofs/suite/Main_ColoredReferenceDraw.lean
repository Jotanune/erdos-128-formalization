import Main_ColoredResidualMean
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section

def refPermutation (two : Bool) : Equiv.Perm (Fin 6) :=
  if two then Equiv.refl _ else
    ⟨![0,5,1,2,3,4],![0,2,3,4,5,1],by intro i;fin_cases i <;> rfl,by intro i;fin_cases i <;> rfl⟩
variable {I : Type} [Fintype I] [DecidableEq I]

def commonMark (E : I→I→Prop) [DecidableRel E] (S : Finset I) (two : Bool) (p : I×I) : Finset I :=
  Sᶜ.filter fun v=> E p.1 v ∧ (two=true → E p.2 v)
def referenceAnchor (E : I→I→Prop) [DecidableRel E] (S : Finset I) (two edge : Bool) (p : I×I) : ℝ :=
  if p.1∈S ∧ (two=true → p.2∈S ∧ decide (E p.1 p.2)=edge) then 1 else 0

theorem common_mark_independent (E : I→I→Prop) [DecidableRel E] (tf : R4Sphere.TF (matrixOf E))
    (S : Finset I) (two : Bool) (p : I×I) : Independent E (commonMark E S two p) := by
  intro i hi j hj edge
  have a: E p.1 i:=(mem_filter.mp hi).2.1
  have b: E p.1 j:=(mem_filter.mp hj).2.1
  have back : E j p.1:=by
    by_contra no
    have same:=tf.symmetry p.1 j
    simp [matrixOf,b,no] at same
  have no:=tf.triangle p.1 i j
  simp [matrixOf,a,edge,back] at no

def referenceDraw (E : I→I→Prop) [DecidableRel E] (S : Finset I) (two edge center other : Bool)
    (T : ℝ) (u : Fin 6→I) :=
  let v:=u ∘ refPermutation two
  let p:=(v 0,v 1)
  referenceAnchor E S two edge p *
    residualKernel (matrixOf E) S (Sᶜ\commonMark E S two p) center other T ((v 2,v 3),(v 4,v 5))

theorem reference_draw_nonnegative (E : I→I→Prop) [DecidableRel E] (S : Finset I)
    (w : V I) (hw : capacities w) (tf : R4Sphere.TF (matrixOf E)) {T : ℝ}
    (tp : 0<T) (bad : T≤beta (matrixOf E) w) (xs : value w S≤1/2)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (two edge center other : Bool) :
    0≤average (sample w 6) (referenceDraw E S two edge center other T) := by
  let π:=productLaw w w
  let F (z : PairTriple I):=referenceAnchor E S two edge z.1 *
    residualKernel (matrixOf E) S (Sᶜ\commonMark E S two z.1) center other T z.2
  change 0≤average (sample w 6) (fun u=>(F ∘ sixPairs I) (u ∘ refPermutation two))
  rw [expectation_permutation,six_pair_average,product_average]
  apply sum_nonneg;intro p _
  apply mul_nonneg (product_probability hw hw |>.1 p)
  change 0≤average (productLaw π π) (fun z=>referenceAnchor E S two edge p * _)
  rw [avg_scale]
  apply mul_nonneg
  · unfold referenceAnchor;split <;> norm_num
  · exact residual_kernel_nonneg E S _ (filter_subset _ _) (common_mark_independent E tf S two p)
      w hw tf tp bad xs bi tri center other
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.common_mark_independent
#print axioms SparseHalfSuite.ColoredCuts.reference_draw_nonnegative
