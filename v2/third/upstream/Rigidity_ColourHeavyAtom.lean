import Rigidity_ColourAtomCap
import Rigidity_ColourSmallAtoms
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At a heavy atom, buy in its second colour after filling a whole mixed
independent set. Only the tied part of the preceding colour contributes. -/
theorem heavy_colour_purchase (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t : ℝ) :
    let S := colourSlice μ W c
    let a := μ.real (S 0 {t})
    1/6≤a → kernelBeta μ W≤a/12 := by
  intro S a big
  have ap : 0<a := (by norm_num : (0:ℝ)<1/6).trans_le big
  let L := S 1 (Iic t)
  let H := S 2 (Ioi t)
  let E := S 2 {t}
  have mc i := (col i).1
  have sm i {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc i m
  have lm := sm 1 (measurableSet_Iic (a:=t))
  have hm := sm 2 (measurableSet_Ioi (a:=t))
  have em := sm 2 (measurableSet_singleton t)
  have different {U V : Set X} (left : U⊆block c 1) (right : V⊆block c 2) : Disjoint U V :=
    disjoint_left.mpr fun x l r=>(by decide : (1 : Fin 3)≠2) ((show c x=1 from left l).symm.trans (right r))
  have lh : Disjoint L H := different (fun _ z=>z.1) (fun _ z=>z.1)
  have le : Disjoint L E := different (fun _ z=>z.1) (fun _ z=>z.1)
  have he : Disjoint H E := disjoint_left.mpr fun _ l r=>(show t<_ from l.2).ne' (show _=t from r.2)
  have low := stable_subset μ (col 1) lm (fun _ z=>z.1)
  have high := stable_subset μ (col 2) hm (fun _ z=>z.1)
  have tie := stable_subset μ (col 2) em (fun _ z=>z.1)
  have order := (ordered_colour_rectangles μ wm wb sy tr c col alpha reg 1 (Iic t) (Ioi t)
    measurableSet_Iic measurableSet_Ioi (fun _ l _ r=>lt_of_le_of_lt l r)).2
  have apart : noEdges μ W L H := order.mono fun _ zero l r=>(zero l r).le.not_gt
  let B : MeasSet X := ⟨L∪H,lm.union hm⟩
  have self {Z : Set X} (st : stableSet μ W Z) : noEdges μ W Z Z := st.2.mono fun _ z l r=>(z l r).le.not_gt
  have stable := independent_union μ (fun p=>(wb p).1) lm hm (self low) apart (noEdges_swap μ sy apart) (self high)
  let U := S 1 (Ioi t)
  have den : L∪U=block c 1 := by
    ext x;constructor
    · rintro (l|r)
      · exact l.1
      · exact r.1
    · intro cx
      rcases le_or_gt (degree (μ.restrict (block c (1+1))) W x) t with l|r
      · exact Or.inl ⟨cx,l⟩
      · exact Or.inr ⟨cx,r⟩
  have lu : Disjoint L U := disjoint_left.mpr fun _ l r=>(show _≤t from l.2).not_gt r.2
  have uh : μ.real U=μ.real H := equal_colour_tails μ wm wb sy tr c col alpha reg t 1 2
  have mb : μ.real B.val=1/3 := by
    rw [show B.val=L∪H from rfl,measureReal_union lh hm,←uh,←measureReal_union lu (sm 1 measurableSet_Ioi),den]
    exact three_colour_masses μ c col alpha 1
  have eMass : μ.real E=a := equal_colour_slices μ wm wb sy tr c col alpha reg 2 0 _ (measurableSet_singleton t)
  let k := (1/6)/a
  have ka : k*a=1/6 := div_mul_cancel₀ _ ap.ne'
  have pay := single_bill μ wm wb sy B ⟨E,em⟩ (disjoint_union_left.mpr ⟨le,he⟩) tie
    (div_nonneg (by norm_num : (0:ℝ)≤1/6) ap.le) ((div_le_one ap).mpr big)
    (by change μ.real B.val+k*μ.real E=1/2;rw [mb,eMass,ka];norm_num)
  let D := S 1 (Iio t)
  let F := S 1 {t}
  have parts : D∪F=L := by
    ext x;constructor
    · rintro (l|r)
      · exact ⟨l.1,(show _<t from l.2).le⟩
      · exact ⟨r.1,(show _=t from r.2).le⟩
    · intro z
      rcases lt_or_eq_of_le (show _≤t from z.2) with l|r
      · exact Or.inl ⟨z.1,l⟩
      · exact Or.inr ⟨z.1,r⟩
  have df : Disjoint D F := disjoint_left.mpr fun _ l r=>(show _<t from l.2).ne (show _=t from r.2)
  have missing := (ordered_colour_rectangles μ wm wb sy tr c col alpha reg 1 (Iio t) {t}
    measurableSet_Iio (measurableSet_singleton _) (fun _ l b eq=>(show b=t from eq).symm ▸ l)).2
  have zero := rectangle_bill_from_value μ wm wb (sm 1 measurableSet_Iio) em missing
  have ff := (tied_colour_half_mass μ wm wb sy tr c col alpha reg t ap).2 1
  have interior : rectangleBill μ W F E=a*(a/2) := by
    have e := rectangle_bill_constant μ wm wb (sm 1 (measurableSet_singleton t)) (ff.mono fun _ h b=>(h b).1)
    change rectangleBill μ W F E=μ.real F*(a/2) at e
    rw [e];congr 1
    exact equal_colour_slices μ wm wb sy tr c col alpha reg 1 0 _ (measurableSet_singleton t)
  have free : rectangleValue μ W H E 0 := (col 2).2.mono fun _ val l r=>val l.1 r.1
  have off := rectangle_bill_from_value μ wm wb hm em free
  change kernelBeta μ W≤rectangleBill μ W B.val B.val/2+k*rectangleBill μ W (L∪H) E at pay
  rw [rectangle_independent μ stable,rectangle_union_left μ wm wb lh hm,off,←parts,
    rectangle_union_left μ wm wb df (sm 1 (measurableSet_singleton t)),zero,interior] at pay
  simp only [zero_div,mul_zero,zero_add,add_zero] at pay
  exact pay.trans_eq (by calc k*(a*(a/2))=(k*a)*a/2 := by ring
                              _ = a/12 := by rw [ka];ring)

theorem regular_three_colour_half (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) : kernelBeta μ W≤1/54 := by
  by_cases small : ∀ t : ℝ,μ.real (colourSlice μ W c 0 {t})≤1/6
  · exact (three_colour_small_atoms μ wm wb sy tr c col alpha reg small).trans (by norm_num)
  · push_neg at small
    obtain ⟨t,tall⟩ := small
    have buy := heavy_colour_purchase μ wm wb sy tr c col alpha reg t tall.le
    have cap := tied_colour_mass_cap μ wm wb sy tr c col alpha reg t
    linarith only [buy,cap]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.heavy_colour_purchase
#print axioms SparseHalfSuite.Graphon.regular_three_colour_half
