import Main_ColoredWedgeParameters
import Main_ForestSiteLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.Wedge
open Cuts DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem normalized_wedge_law (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S : Finset I)
    (minimum : ∀ U,insideCost A w S≤ insideCost A w U) (cap : ∀ i,row A w i≤919/2500)
    {x₀ L₀ : ℝ} (xp : 0<x₀) (small : x₀<1/2) (mass : value w S=x₀)
    (crossing : form A (shore w S) (shore w Sᶜ)=x₀*(1-x₀)*L₀):
    let y₀:=1-x₀
    let X:=shore w S
    let Y:=shore w Sᶜ
    let ν (i:I):=Y i/y₀
    (∑ i,X i)=x₀ ∧ capacities ν ∧ (fun i=>y₀*ν i)=Y ∧ (fun i=>X i+y₀*ν i)=w ∧
    energy A ν=energy A Y/y₀^2 ∧ average ν (fun i=>row A X i/x₀)=L₀ ∧
    ∀ i,0<ν i → row A ν i≤(919/2500)/2/y₀:=by
  intro y₀ X Y ν
  have yp : 0<y₀:=by dsimp only [y₀];linarith
  have mx : (∑ i,X i)=x₀:=by simpa [X,shore,value] using mass
  have decomp:=congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
  change (∑ i,(X i+Y i))=∑ i,w i at decomp
  rw [sum_add_distrib,mx,hw.2] at decomp
  have my : ∑ i,Y i=y₀:=by dsimp only [y₀];linarith only [decomp]
  have orig : (fun i=>y₀*ν i)=Y:=by funext i;dsimp only [ν];field_simp
  have split : (fun i=>X i+y₀*ν i)=w:=by
    calc _=(fun i=>X i+Y i):=funext (fun i=>congrArg (X i+·) (congrFun orig i))
         _=w:=shore_decomposition w S
  have bill:=R4Rounding.costScale A ν y₀
  rw [orig] at bill
  change energy A Y=y₀^2*energy A ν at bill
  have law:=priced_moments A tf.symmetry hw S mx my xp yp
  have total:=R4Rounding.splitCost A tf.symmetry X Y 1 1
  simp only [one_mul,one_pow,mul_one] at total
  have graph : (fun i=>X i+Y i)=w:=shore_decomposition w S
  rw [graph] at total
  have cut : energy A w-insideCost A w S=form A X Y:=by unfold insideCost;linarith only [total]
  have Llaw:=law.2.2.2.2
  rw [cut,crossing] at Llaw
  change average ν (fun i=>row A X i/x₀)=x₀*y₀*L₀/(x₀*y₀) at Llaw
  refine ⟨mx,law.2.2.1,orig,split,(eq_div_iff (pow_ne_zero 2 yp.ne')).mpr (by rw [bill,mul_comm]),
    Llaw.trans (by field_simp),?_⟩
  intro i live
  have move:=support_guard A tf.symmetry tf.diagonal w S minimum xp yp i live
  have totaldeg:row A w i=row A X i+row A Y i:=by
    conv_lhs=>rw [←graph];simp [row,mul_add,sum_add_distrib]
    rfl
  have scaled : row A ν i=row A Y i/y₀:=by
    simp only [row,ν,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  have a1:y₀*(row A Y i/y₀)=row A Y i:=by field_simp
  have a2:x₀*(row A X i/x₀)=row A X i:=by field_simp
  change y₀*(row A Y i/y₀)≤x₀*(row A X i/x₀) at move
  rw [a1,a2] at move
  rw [scaled]
  apply div_le_div_of_nonneg_right _ yp.le
  linarith only [cap i,totaldeg,move]
end
end SparseHalfSuite.ColoredCuts.Wedge
#print axioms SparseHalfSuite.ColoredCuts.Wedge.normalized_wedge_law
