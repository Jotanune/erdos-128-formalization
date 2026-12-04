import Rigidity_PatternFiniteLevels
import Rigidity_PatternRefinement
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

def InterfacePatch.Fits (D : InterfacePatch X) (μ : Measure X) (W : X×X→ℝ) (P Q : Set X) :=
  ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈P → y∈Q →
    W (x,y)=(if D.value (D.left x) (D.right y) then 1 else 0)

theorem InterfacePatch.on_product (D : InterfacePatch X) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) {P Q : Set X} (pm : MeasurableSet P)
    (qm : MeasurableSet Q) (fits : D.Fits μ W P Q) :
    ∀ᵐ p ∂(μ.prod μ),p.1∈P → p.2∈Q → W p=(if D.value (D.left p.1) (D.right p.2) then 1 else 0) := by
  classical
  letI : MeasurableSpace D.Left:=⊤
  letI : MeasurableSpace D.Right:=⊤
  have lm : Measurable D.left:=measurable_to_countable' (fun i=>D.leftMeas i)
  have rm : Measurable D.right:=measurable_to_countable' (fun i=>D.rightMeas i)
  let f (z : D.Left×D.Right) : ℝ:=if D.value z.1 z.2 then 1 else 0
  have mf:=(measurable_of_countable f).comp ((lm.comp measurable_fst).prodMk (rm.comp measurable_snd))
  let V:=((P×ˢQ)ᶜ ∪ {z | W z=f (D.left z.1,D.right z.2)})
  have vm : MeasurableSet V := (pm.prod qm).compl.union (measurableSet_eq_fun wm mf)
  have rect : {p : X×X | p.1∈P → p.2∈Q → W p=(if D.value (D.left p.1) (D.right p.2) then 1 else 0)}=V := by
    ext z;simp only [V,Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,Set.mem_prod,f];tauto
  exact (Measure.ae_prod_iff_ae_ae (rect ▸ vm)).mpr fits

theorem finite_height_patch {W : X×X→ℝ} (μ : Measure X) (P Q : Set X)
    (h k : X→ℤ) (L R : Finset ℤ) (hl : ∀ x,h x∈L) (kr : ∀ x,k x∈R)
    (hm : ∀ a,MeasurableSet {x | h x=a}) (km : ∀ a,MeasurableSet {x | k x=a})
    (order : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈P → y∈Q → W (x,y)=(if k y<h x then 1 else 0)) :
    ∃ D : InterfacePatch X,D.Fits μ W P Q := by
  let D : InterfacePatch X := {
    Left:=L, Right:=R
    left:=fun x=>⟨h x,hl x⟩
    right:=fun x=>⟨k x,kr x⟩
    leftMeas:=by intro i;simpa only [block,Subtype.ext_iff] using hm i.val
    rightMeas:=by intro i;simpa only [block,Subtype.ext_iff] using km i.val
    value:=fun u v=>decide (v.val<u.val)}
  refine ⟨D,?_⟩;simpa only [InterfacePatch.Fits,D,decide_eq_true_eq] using order

namespace PatternTriangle
variable {m : ℕ}

theorem finite_pair_patch (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (pos : 0<m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (surplus : 0<∑ i,C.slack μ W B i) (i : Fin 3) :
    ∃ D : InterfacePatch X,D.Fits μ W (C.part B i) (C.part B (i+1)) := by
  obtain ⟨H,L,bound,meas,_,ok⟩:=C.finite_positive_block μ wm wb sy triangle regular B stable pos size cover surplus
  exact finite_height_patch μ _ _ _ _ _ _ (bound i) (bound (i+1)) (meas i) (meas (i+1)) (ok i)
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.InterfacePatch.on_product
#print axioms SparseHalfSuite.Graphon.finite_height_patch
#print axioms SparseHalfSuite.Graphon.PatternTriangle.finite_pair_patch
