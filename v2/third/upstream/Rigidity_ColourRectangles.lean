import Rigidity_ColourLaw
import Rigidity_ColourOrder
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def rectangleValue (μ : Measure X) (W : X×X→ℝ) (S T : Set X) (v : ℝ) :=
  ∀ᵐ p ∂(μ.prod μ),p.1∈S → p.2∈T → W p=v

theorem rectangle_value_sections (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) {S T : Set X} (sm : MeasurableSet S) (tm : MeasurableSet T) (v : ℝ) :
    rectangleValue μ W S T v ↔ ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈S → y∈T → W (x,y)=v := by
  apply Measure.ae_prod_iff_ae_ae
  convert (sm.prod tm).compl.union (measurableSet_eq_fun wm measurable_const) using 1
  ext p;simp only [mem_setOf_eq,mem_union,mem_compl_iff,mem_prod];tauto

theorem rectangle_value_swap (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap) {S T : Set X} {v : ℝ}
    (h : rectangleValue μ W S T v) : rectangleValue μ W T S v := by
  have swap := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae h
  filter_upwards [swap,sy] with p val eq
  exact fun st ts=>eq.trans (val ts st)

theorem rectangle_value_degree (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) {S T : Set X} (sm : MeasurableSet S) (tm : MeasurableSet T) {v : ℝ}
    (h : rectangleValue μ W S T v) :
    ∀ᵐ x ∂μ,x∈S → degree (μ.restrict T) W x=μ.real T*v := by
  filter_upwards [(rectangle_value_sections μ wm sm tm v).mp h] with x row
  intro xs
  have eq : (fun y=>W (x,y))=ᵐ[μ.restrict T] fun _=>v :=
    (ae_restrict_iff' tm).mpr (row.mono (fun _ z=>z xs))
  rw [degree,integral_congr_ae eq,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]

/-- Every pair of separated Borel ranges yields a zero or one rectangle.
The higher range sees the lower range in the forward cyclic direction. -/
theorem ordered_colour_rectangles (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (i : Fin 3)
    (L H : Set ℝ) (lm : MeasurableSet L) (hm : MeasurableSet H)
    (sep : ∀ a∈L,∀ b∈H,a<b) :
    let S := colourSlice μ W c
    rectangleValue μ W (S i H) (S (i+1) L) 1 ∧ rectangleValue μ W (S i L) (S (i+1) H) 0 := by
  intro S
  have order := oriented_colour_order μ wm wb sy tr c col alpha reg
  have ms k {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c (fun j=>(col j).1) k m
  constructor
  · apply (rectangle_value_sections μ wm (ms i hm) (ms (i+1) lm) 1).mpr
    filter_upwards [order] with x row
    filter_upwards [row] with y pair
    intro hx hy
    have xi : c x=i := hx.1
    have yi : c y=i+1 := hy.1
    apply (pair (by rw [xi,yi])).1
    rw [xi,yi];exact sep _ hy.2 _ hx.2
  · apply (rectangle_value_sections μ wm (ms i lm) (ms (i+1) hm) 0).mpr
    filter_upwards [order] with x row
    filter_upwards [row] with y pair
    intro hx hy
    have xi : c x=i := hx.1
    have yi : c y=i+1 := hy.1
    apply (pair (by rw [xi,yi])).2
    rw [xi,yi];exact sep _ hx.2 _ hy.2
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.rectangle_value_sections
#print axioms SparseHalfSuite.Graphon.rectangle_value_swap
#print axioms SparseHalfSuite.Graphon.rectangle_value_degree
#print axioms SparseHalfSuite.Graphon.ordered_colour_rectangles
