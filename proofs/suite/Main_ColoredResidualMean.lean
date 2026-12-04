import Main_ColoredResidualBudget
import Main_ColoredResidualSample
import Main_RegionalSections
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def residualKernel (A : M I) (S R : Finset I) (center other : Bool) (T : ℝ) :=
  let B:=if other then Sᶜ else S
  anchorPolynomial center other (pairSame A B B) (pairSame A S R) (pairSame A Sᶜ Sᶜ) (pairSame A R R)
    (memberPay R) (memberPay Sᶜ-memberPay S) T

theorem residual_kernel_nonneg (E : I→I→Prop) [DecidableRel E] (S U : Finset I) (sub : U⊆Sᶜ)
    (ind : Independent E U) (w : V I) (hw : capacities w) (tf : R4Sphere.TF (matrixOf E))
    {T : ℝ} (tp : 0<T) (bad : T≤beta (matrixOf E) w) (small : value w S≤1/2)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) (center other : Bool) :
    let π:=productLaw w w
    0≤average (productLaw π π) (residualKernel (matrixOf E) S (Sᶜ\U) center other T) := by
  intro π
  let R:=Sᶜ\U
  let A:=matrixOf E
  let x:=value w S
  let y:=value w Sᶜ
  let a:=value w U
  let m:=value w R
  let t:=1/2-x
  have sm (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have join : (fun i=>shore w U i+shore w R i)=shore w Sᶜ := by
    funext i;by_cases hu:i∈U
    · simp [R,shore,hu,sub hu]
    · by_cases hs:i∈S <;> simp [R,shore,hu,hs]
  have whole : (fun i=>shore w S i+shore w U i+shore w R i)=w := by
    simp_rw [add_assoc];calc
      _ = (fun i=>shore w S i+shore w Sᶜ i):=by funext i;rw [congrFun join i]
      _ = w:=shore_decomposition w S
  have mass : x+a+m=1:=by rw [←hw.2,←whole,sum_add_distrib,sum_add_distrib,sm,sm,sm]
  have xy : x+y=1:=by
    change value w S+value w Sᶜ=1
    exact (by rw [←sm S,←sm Sᶜ,←sum_add_distrib,shore_decomposition,hw.2])
  have tiny : a<1/2:=lt_of_not_ge (fun h=>(tp.trans_le bad).not_ge (large_independent hw U ind h))
  have quota : 0≤t ∧ t<m:=by dsimp only [t,x] at *;constructor <;> linarith only [mass,small,tiny]
  have phys:=residual_budgets (T:=T) A tf (shore w S) (shore w U) (shore w R) (shore_nonneg hw S)
    (shore_nonneg hw U) (shore_nonneg hw R) (by rw [whole];exact hw) (sm R) (quota.1.trans_lt quota.2) ⟨quota.1,quota.2.le⟩
    (by change 1/2-x=1/2-_;rw [sm S]) (TraceCut.independent_zero w ind) bi tri (by rw [whole];exact bad)
  rw [join] at phys
  change 0≤average (productLaw π π) (residualKernel A S R center other T)
  unfold residualKernel
  rw [anchor_polynomial_mean w hw,map_sub,member_mass,member_mass,member_mass,pair_payment,pair_payment,pair_payment,pair_payment]
  have kt : (value w Sᶜ-value w S)/2=t:=by dsimp only [t];change (y-x)/2=1/2-x;linarith only [xy]
  rw [kt]
  cases center <;> cases other <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    dsimp only [energy,R4Rounding.cost] at phys <;> first | exact phys.1 | exact phys.2.2.1 | linarith only [phys.2.1] | linarith only [phys.2.2.2]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.residual_kernel_nonneg
