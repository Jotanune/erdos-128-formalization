import Rigidity_ColourTails
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def colourSlice (μ : Measure X) (W : X×X→ℝ) (c : X→Fin 3) (i : Fin 3) (B : Set ℝ) :=
  block c i ∩ (degree (μ.restrict (block c (i+1))) W ⁻¹' B)

theorem measurable_colourSlice (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (c : X→Fin 3) (mc : ∀ i, MeasurableSet (block c i)) (i : Fin 3)
    {B : Set ℝ} (bm : MeasurableSet B) : MeasurableSet (colourSlice μ W c i B) :=
  (mc i).inter (measurable_degree _ wm bm)

/-- The three colour laws agree on every Borel set, including single atoms. -/
theorem equal_colour_slices (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (i j : Fin 3) (B : Set ℝ) (bm : MeasurableSet B) :
    μ.real (colourSlice μ W c i B)=μ.real (colourSlice μ W c j B) := by
  let d k := degree (μ.restrict (block c (k+1))) W
  let ν k := Measure.map (d k) (μ.restrict (block c k))
  have dm k : Measurable (d k) := measurable_degree _ wm
  have slice k (S : Set ℝ) (ms : MeasurableSet S) : (ν k).real S=μ.real (colourSlice μ W c k S) := by
    change ((Measure.map (d k) (μ.restrict (block c k))) S).toReal=_
    rw [Measure.map_apply (dm k) ms,Measure.restrict_apply (dm k ms),inter_comm];rfl
  have full k : (ν k).real univ=1/3 := by
    rw [slice _ _ MeasurableSet.univ]
    simpa [colourSlice] using three_colour_masses μ c col alpha k
  have high t : (ν i).real (Ioi t)=(ν j).real (Ioi t) := by
    rw [slice _ _ measurableSet_Ioi,slice _ _ measurableSet_Ioi]
    exact equal_colour_tails μ wm wb sy tr c col alpha reg t i j
  have same : ν i=ν j := by
    apply Measure.ext_of_Iic
    intro t
    have a := measureReal_add_measureReal_compl (μ:=ν i) (s:=Iic t) measurableSet_Iic
    have b := measureReal_add_measureReal_compl (μ:=ν j) (s:=Iic t) measurableSet_Iic
    rw [compl_Iic,full] at a b
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ν i).real (Iic t)=(ν j).real (Iic t);linarith only [a,b,high t]
  rw [←slice _ _ bm,←slice _ _ bm,same]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.measurable_colourSlice
#print axioms SparseHalfSuite.Graphon.equal_colour_slices
