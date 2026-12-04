import Rigidity_PatternBalancedStructure
import Rigidity_ColourAtomMass
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def scoreBand (F : Fin 3→Set X) (d : Fin 3→X→ℝ) (i : Fin 3) (S : Set ℝ) := F i ∩ d i ⁻¹' S

theorem band_measurable (F : Fin 3→Set X) (d : Fin 3→X→ℝ) (fm : ∀ i,MeasurableSet (F i))
    (dm : ∀ i,Measurable (d i)) (i : Fin 3) {S : Set ℝ} (ms : MeasurableSet S) :
    MeasurableSet (scoreBand F d i S) := (fm i).inter (dm i ms)

theorem band_law (μ : Measure X) [IsFiniteMeasure μ] (F : Fin 3→Set X) (d : Fin 3→X→ℝ)
    (dm : ∀ i,Measurable (d i)) (law : ∀ i j,Measure.map (d i) (μ.restrict (F i))=Measure.map (d j) (μ.restrict (F j)))
    (i j : Fin 3) (S : Set ℝ) (ms : MeasurableSet S) : μ.real (scoreBand F d i S)=μ.real (scoreBand F d j S) := by
  have read (k : Fin 3) : (Measure.map (d k) (μ.restrict (F k))).real S=μ.real (scoreBand F d k S) := by
    change ((Measure.map (d k) (μ.restrict (F k))) S).toReal=_
    rw [Measure.map_apply (dm k) ms,Measure.restrict_apply (dm k ms),inter_comm];rfl
  rw [←read i,←read j,law i j]

omit [MeasurableSpace X] in
theorem band_parts (F : Fin 3→Set X) (d : Fin 3→X→ℝ) (i : Fin 3) (t : ℝ) :
    let S:=scoreBand F d i
    S (Iio t) ∪ S {t} ∪ S (Ioi t)=F i ∧ Disjoint (S (Iio t)) (S {t}) ∧ Disjoint (S (Iio t)∪S {t}) (S (Ioi t)) := by
  intro S
  refine ⟨?_,?_,?_⟩
  · ext x;constructor
    · rintro ((l|e)|h)
      · exact l.1
      · exact e.1
      · exact h.1
    · intro hx
      rcases lt_trichotomy (d i x) t with l|e|h
      · exact Or.inl (Or.inl ⟨hx,l⟩)
      · exact Or.inl (Or.inr ⟨hx,e⟩)
      · exact Or.inr ⟨hx,h⟩
  · exact disjoint_left.mpr fun _ l e=>(show _<t from l.2).ne (show _=t from e.2)
  · refine disjoint_left.mpr fun _ z h=>?_
    rcases z with l|e
    · exact (show _<t from l.2).not_gt h.2
    · exact (show t<_ from h.2).ne' (show _=t from e.2)

theorem band_degree_split (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (F : Fin 3→Set X) (d : Fin 3→X→ℝ) (fm : ∀ i,MeasurableSet (F i)) (dm : ∀ i,Measurable (d i))
    (i : Fin 3) (t : ℝ) (x : X) :
    let S:=scoreBand F d i
    degree (μ.restrict (F i)) W x=degree (μ.restrict (S (Iio t))) W x+degree (μ.restrict (S {t})) W x+degree (μ.restrict (S (Ioi t))) W x := by
  intro S
  obtain ⟨all,ds,de⟩:=band_parts F d i t
  conv_lhs => rw [←all]
  rw [degree_union μ wm wb de (band_measurable F d fm dm i measurableSet_Ioi),
    degree_union μ wm wb ds (band_measurable F d fm dm i (measurableSet_singleton _))]

def OrderedParts (μ : Measure X) (W : X×X→ℝ) (F : Fin 3→Set X) (d : Fin 3→X→ℝ) := ∀ i : Fin 3,
  ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈F i → y∈F (i+1) → (d (i+1) y<d i x → W (x,y)=1) ∧ (d i x<d (i+1) y → W (x,y)=0)

theorem band_rectangles (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W)
    (F : Fin 3→Set X) (d : Fin 3→X→ℝ) (fm : ∀ i,MeasurableSet (F i)) (dm : ∀ i,Measurable (d i))
    (order : OrderedParts μ W F d) (i : Fin 3) (L H : Set ℝ) (lm : MeasurableSet L) (hm : MeasurableSet H)
    (sep : ∀ a∈L,∀ b∈H,a<b) :
    let S:=scoreBand F d
    rectangleValue μ W (S i H) (S (i+1) L) 1 ∧ rectangleValue μ W (S i L) (S (i+1) H) 0 := by
  intro S
  have ms k {T : Set ℝ} (m : MeasurableSet T):=band_measurable F d fm dm k m
  constructor
  · apply (rectangle_value_sections μ wm (ms i hm) (ms (i+1) lm) 1).mpr
    filter_upwards [order i] with x row
    filter_upwards [row] with y pair
    exact fun hx hy=>(pair hx.1 hy.1).1 (sep _ hy.2 _ hx.2)
  · apply (rectangle_value_sections μ wm (ms i lm) (ms (i+1) hm) 0).mpr
    filter_upwards [order i] with x row
    filter_upwards [row] with y pair
    exact fun hx hy=>(pair hx.1 hy.1).2 (sep _ hx.2 _ hy.2)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.band_measurable
#print axioms SparseHalfSuite.Graphon.band_law
#print axioms SparseHalfSuite.Graphon.band_parts
#print axioms SparseHalfSuite.Graphon.band_degree_split
#print axioms SparseHalfSuite.Graphon.band_rectangles
