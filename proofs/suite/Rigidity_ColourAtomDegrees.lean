import Rigidity_ColourRectangles
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem colour_partition (μ : Measure X) (W : X×X→ℝ) (c : X→Fin 3) (i : Fin 3) (t : ℝ) :
    let S := colourSlice μ W c i
    S (Iio t) ∪ S {t} ∪ S (Ioi t)=block c i ∧ Disjoint (S (Iio t)) (S {t}) ∧
      Disjoint (S (Iio t) ∪ S {t}) (S (Ioi t)) := by
  intro S
  have all : S (Iio t) ∪ S {t} ∪ S (Ioi t)=block c i := by
    ext z;constructor
    · rintro ((l|e)|h)
      · exact l.1
      · exact e.1
      · exact h.1
    · intro hz
      rcases lt_trichotomy (degree (μ.restrict (block c (i+1))) W z) t with l|e|h
      · exact Or.inl (Or.inl ⟨hz,l⟩)
      · exact Or.inl (Or.inr ⟨hz,e⟩)
      · exact Or.inr ⟨hz,h⟩
  have ds : Disjoint (S (Iio t)) (S {t}) := by
    refine disjoint_left.mpr fun _ l e=>?_
    exact (show _<t from l.2).ne (show _=t from e.2)
  have de : Disjoint (S (Iio t) ∪ S {t}) (S (Ioi t)) := by
    refine disjoint_left.mpr fun _ v r=>?_
    rcases v with l|e
    · exact (show _<t from l.2).not_gt r.2
    · exact (show t<_ from r.2).ne' (show _=t from e.2)
  exact ⟨all,ds,de⟩

theorem split_colour_degree (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (c : X→Fin 3) (mc : ∀ i, MeasurableSet (block c i))
    (i : Fin 3) (t : ℝ) (x : X) :
    let S := colourSlice μ W c i
    degree (μ.restrict (block c i)) W x =
      degree (μ.restrict (S (Iio t))) W x+degree (μ.restrict (S {t})) W x+degree (μ.restrict (S (Ioi t))) W x := by
  intro S
  have sm {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc i m
  obtain ⟨all,ds,de⟩ := colour_partition μ W c i t
  conv_lhs => rw [←all]
  rw [degree_union μ wm wb de (sm measurableSet_Ioi),degree_union μ wm wb ds (sm (measurableSet_singleton _))]

/-- At a tied level the outgoing and incoming degrees inside the level are
constant. The off-level part is exactly the lower or upper tail respectively. -/
theorem tied_colour_degrees (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (i : Fin 3) (t : ℝ) :
    let S := colourSlice μ W c
    let l := μ.real (S 0 (Iio t))
    let h := μ.real (S 0 (Ioi t))
    ∀ᵐ x ∂μ,x∈S i {t} →
      degree (μ.restrict (S (i+1) {t})) W x=t-l ∧
      degree (μ.restrict (S (i+2) {t})) W x=1/3-t-h := by
  intro S l h
  have mc j := (col j).1
  have sm j {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc j m
  have lt1 : ∀ a∈Iio t,∀ b∈({t} : Set ℝ),a<b := by intro a ha b hb;exact (show b=t from hb).symm ▸ ha
  have lt2 : ∀ a∈({t} : Set ℝ),∀ b∈Ioi t,a<b := by intro a ha b hb;exact (show a=t from ha).symm ▸ hb
  have left j := ordered_colour_rectangles μ wm wb sy tr c col alpha reg j _ _ measurableSet_Iio (measurableSet_singleton _) lt1
  have right j := ordered_colour_rectangles μ wm wb sy tr c col alpha reg j _ _ (measurableSet_singleton _) measurableSet_Ioi lt2
  have next : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
  have backL := (left (i+2)).2
  have backH := (right (i+2)).1
  rw [next] at backL backH
  have degs := three_colour_degrees μ wm wb c col reg
  have outL := rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+1) measurableSet_Iio) (left i).1
  have outH := rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+1) measurableSet_Ioi) (right i).2
  have inL := rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+2) measurableSet_Iio) (rectangle_value_swap μ sy backL)
  have inH := rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+2) measurableSet_Ioi) (rectangle_value_swap μ sy backH)
  filter_upwards [degs,outL,outH,inL,inH] with x row ol oh il ih
  intro xt
  have xi : c x=i := xt.1
  have value : degree (μ.restrict (block c (i+1))) W x=t := xt.2
  rw [xi,value] at row
  have first := split_colour_degree μ wm wb c mc (i+1) t x
  have second := split_colour_degree μ wm wb c mc (i+2) t x
  have eL := equal_colour_slices μ wm wb sy tr c col alpha reg (i+1) 0 (Iio t) measurableSet_Iio
  have eH := equal_colour_slices μ wm wb sy tr c col alpha reg (i+2) 0 (Ioi t) measurableSet_Ioi
  dsimp only at first second
  rw [ol xt,oh xt,mul_one,mul_zero,add_zero,eL,value] at first
  rw [il xt,ih xt,mul_zero,mul_one,zero_add,eH] at second
  exact ⟨by linarith only [first],by linarith only [second,row]⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.colour_partition
#print axioms SparseHalfSuite.Graphon.split_colour_degree
#print axioms SparseHalfSuite.Graphon.tied_colour_degrees
