import Rigidity_PatternSlack
import Rigidity_KernelReserveTransfer
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

structure PatternTriangle (J : Type) [DecidableEq J] (m : ℕ) where
  shape : Fin 3→Finset J
  size : ∀ i,(shape i).card=m
  apart : ∀ i j,i≠j → Disjoint (shape i) (shape j)

namespace PatternTriangle
variable {m : ℕ}
def part (C : PatternTriangle J m) (B : J→Set X) (i : Fin 3) := patternFibre B (C.shape i)
def pair (C : PatternTriangle J m) (B : J→Set X) (i : Fin 3) := C.part B (i+1)∪C.part B (i+2)
def slack (C : PatternTriangle J m) (μ : Measure X) (W : X×X→ℝ) (B : J→Set X) (i : Fin 3) :=
  μ.real (C.part B i)-(μ.real (C.pair B i)-localAlpha μ W (C.pair B i))

omit [Fintype J] in
theorem different (C : PatternTriangle J m) (pos : 0<m) {i j : Fin 3} (ij : i≠j) : C.shape i≠C.shape j := by
  intro eq
  have dis:=C.apart i j ij
  rw [←eq,Finset.disjoint_self_iff_empty] at dis
  have count:=C.size i;rw [dis,Finset.card_empty] at count;omega

omit [MeasurableSpace X] in
theorem parts_disjoint (C : PatternTriangle J m) (B : J→Set X) (pos : 0<m) {i j : Fin 3} (ij : i≠j) :
    Disjoint (C.part B i) (C.part B j) :=
  Set.disjoint_left.mpr fun _ l r=>C.different pos ij ((show membershipPattern B _=C.shape i from l).symm.trans r)

theorem triple_degree (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (pos : 0<m) (size : Fintype.card J=3*m)
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) (i : Fin 3) :
    ∀ᵐ x ∂μ,x∈C.part B i →
      degree (μ.restrict (C.part B (i+1))) W x+degree (μ.restrict (C.part B (i+2))) W x=
        (∑ j,μ.real (C.part B j))-2*μ.real (C.part B i)+C.slack μ W B i := by
  let T:=C.pair B i
  have jm j : MeasurableSet (C.part B j) := measurable_patternFibre (fun k=>(stable k).1) _
  have ij : i≠i+1 := (by decide : ∀ j : Fin 3,j≠j+1) i
  have ik : i≠i+2 := (by decide : ∀ j : Fin 3,j≠j+2) i
  have jk : i+1≠i+2 := (by decide : ∀ j : Fin 3,j+1≠j+2) i
  have rect:=C.parts_disjoint B pos jk
  have tm : MeasurableSet T := (jm _).union (jm _)
  have sizeT : μ.real T=μ.real (C.part B (i+1))+μ.real (C.part B (i+2)) := measureReal_union rect (jm _)
  have sm : (∑ j,μ.real (C.part B j))=μ.real (C.part B i)+μ.real (C.part B (i+1))+μ.real (C.part B (i+2)) := by
    let f j:=μ.real (C.part B j)
    change (∑ j,f j)=f i+f (i+1)+f (i+2)
    rw [Fin.sum_univ_three];fin_cases i
    · rfl
    · change _=f 1+f 2+f 0;ring
    · change _=f 2+f 0+f 1;ring
  have rows:=row_pair_alpha μ wm wb sy triangle regular B stable size cover (C.size i) (C.size (i+1)) (C.size (i+2))
    (C.apart _ _ ij) (C.apart _ _ ik) (C.apart _ _ jk)
  have bin:=Measure.ae_ae_of_ae_prod (independence_degree_saturation μ wm wb triangle regular).2
  filter_upwards [rows,bin] with x row bit
  intro hx
  have nm : MeasurableSet (neighbours W x) := measurable_prodMk_left (measurable_edges wm)
  have value : degree (μ.restrict T) W x=μ.real (neighbours W x∩T) := by
    have same : ∀ᵐ y ∂μ.restrict T,W (x,y)=(neighbours W x).indicator (fun _=>(1:ℝ)) y := ae_restrict_of_ae bit
    change (∫ y in T,W (x,y) ∂μ)=_
    rw [integral_congr_ae same,integral_indicator_const _ nm,smul_eq_mul,mul_one,measureReal_restrict_apply nm]
  have sumD:=degree_union μ wm wb rect (jm _) x
  change degree (μ.restrict T) W x=_ at sumD
  have localMass : μ.real (neighbours W x∩T)=localAlpha μ W T :=row hx
  change _=_-2*_+(μ.real (C.part B i)-(μ.real T-localAlpha μ W T))
  linarith only [sumD,value,localMass,sm,sizeT]
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.different
#print axioms SparseHalfSuite.Graphon.PatternTriangle.parts_disjoint
#print axioms SparseHalfSuite.Graphon.PatternTriangle.triple_degree
