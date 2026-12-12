import Rigidity_ColourAtomMass
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At every threshold the edge mass between two consecutive upper tails
is half the square of their common mass. This argument also covers diffuse levels. -/
theorem prefix_rectangle (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t : ℝ) :
    let H i := colourSlice μ W c i (Ioi t)
    let h := μ.real (H 0)
    ∀ i, rectangleBill μ W (H i) (H (i+1))=h^2/2 := by
  intro H h
  let L i := colourSlice μ W c i (Iic t)
  have mc i := (col i).1
  have sm i {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc i m
  have hm i := sm i (measurableSet_Ioi (a:=t))
  have lm i := sm i (measurableSet_Iic (a:=t))
  have hmassa (i) : μ.real (H i)=h := equal_colour_tails μ wm wb sy tr c col alpha reg t i 0
  have split (i : Fin 3) : L i ∪ H i=block c i ∧ Disjoint (L i) (H i) := by
    constructor
    · ext x;constructor
      · rintro (l|r)
        · exact l.1
        · exact r.1
      · intro ci
        rcases le_or_gt (degree (μ.restrict (block c (i+1))) W x) t with l|r
        · exact Or.inl ⟨ci,l⟩
        · exact Or.inr ⟨ci,r⟩
    · exact disjoint_left.mpr fun _ l r=>(show _≤t from l.2).not_gt r.2
  have lmassa i : μ.real (L i)=1/3-h := by
    have mass := three_colour_masses μ c col alpha i
    rw [←(split i).1,measureReal_union (split i).2 (hm i),hmassa] at mass
    linarith
  have order i := ordered_colour_rectangles μ wm wb sy tr c col alpha reg i (Iic t) (Ioi t)
    measurableSet_Iic measurableSet_Ioi (fun _ a _ b=>lt_of_le_of_lt a b)
  let d S := degree (μ.restrict S) W
  let R i := rectangleBill μ W (H i) (H (i+1))
  have both i : R i+R (i+2)=h^2 := by
    have prev : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
    have rev := (order (i+2)).2
    rw [prev] at rev
    have eb := rectangle_value_degree μ wm (hm i) (lm (i+2)) (rectangle_value_swap μ sy rev)
    have ef := rectangle_value_degree μ wm (hm i) (lm (i+1)) (order i).1
    have regular := three_colour_degrees μ wm wb c col reg
    have sum : ∀ᵐ x ∂μ,x∈H i → d (H (i+1)) x+d (H (i+2)) x=h := by
      filter_upwards [eb,ef,regular] with x back fore degrees
      intro hx
      have xi : c x=i := hx.1
      rw [xi] at degrees
      have eq := degree_union μ wm wb (split (i+1)).2 (hm (i+1)) x
      rw [(split (i+1)).1] at eq
      have dp := degree_union μ wm wb (split (i+2)).2 (hm (i+2)) x
      rw [(split (i+2)).1] at dp
      rw [fore hx,mul_one,lmassa] at eq
      rw [back hx,mul_zero,zero_add] at dp
      change degree (μ.restrict (H (i+1))) W x+degree (μ.restrict (H (i+2))) W x=h
      linarith only [degrees,eq,dp]
    have eq := integral_congr_ae (μ:=μ.restrict (H i)) ((ae_restrict_iff' (hm i)).mpr sum)
    have int j := bounded_integrable (μ.restrict (H i)) (measurable_degree (μ.restrict (H j)) wm)
      (degree_range (μ.restrict (H j)) wm wb)
    change (∫ x,d (H (i+1)) x+d (H (i+2)) x ∂μ.restrict (H i))=∫ _,h ∂μ.restrict (H i) at eq
    rw [integral_add (int _) (int _),integral_const,smul_eq_mul,measureReal_restrict_apply_univ,hmassa] at eq
    change rectangleBill μ W (H i) (H (i+1))+rectangleBill μ W (H (i+2)) (H (i+2+1))=h^2
    rw [prev,rectangle_reverse μ sy (H i) (H (i+2)),rectangle_rows μ wm wb,rectangle_rows μ wm wb,pow_two]
    exact eq
  have z := both 0
  have o := both 1
  have t' := both 2
  change R 0+R 2=h^2 at z
  change R 1+R 0=h^2 at o
  change R 2+R 1=h^2 at t'
  intro i;fin_cases i
  · change R 0=h^2/2;linarith only [z,o,t']
  · change R 1=h^2/2;linarith only [z,o,t']
  · change R 2=h^2/2;linarith only [z,o,t']
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.prefix_rectangle
