import Rigidity_ColourPrefix
import Rigidity_KernelExtendBuy
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem rectangle_bill_from_value (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) {S T : Set X}
    (sm : MeasurableSet S) (tm : MeasurableSet T) {v : ℝ} (val : rectangleValue μ W S T v) :
    rectangleBill μ W S T=μ.real S*(μ.real T*v) :=
  rectangle_bill_constant μ wm wb sm (rectangle_value_degree μ wm sm tm val)

/-- Fill one colour, the upper tail of the next one, and a common fraction
of its threshold atom. Only the part of the atom cut by the quota adds a penalty. -/
theorem prefix_half_purchase (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (t k : ℝ) (k0 : 0≤k) (k1 : k≤1) :
    let S := colourSlice μ W c
    let h := μ.real (S 0 (Ioi t))
    let a := μ.real (S 0 {t})
    h+k*a=1/6 → kernelBeta μ W≤1/72+(k*a)*(a-k*a)/2 := by
  intro S h a quota
  let C := block c 0
  let H := S 1 (Ioi t)
  let E := S 1 {t}
  have mc j := (col j).1
  have sm j {B : Set ℝ} (m : MeasurableSet B) := measurable_colourSlice μ wm c mc j m
  have hm := sm 1 (measurableSet_Ioi (a:=t))
  have em := sm 1 (measurableSet_singleton t)
  have he : Disjoint H E := disjoint_left.mpr fun _ l r=>(show t<_ from l.2).ne' (show _=t from r.2)
  have dis {Z : Set X} (sub : Z⊆block c 1) : Disjoint C Z := by
    refine disjoint_left.mpr fun x hx hz=>?_
    exact (by decide : (0 : Fin 3)≠1) ((show c x=0 from hx).symm.trans (sub hz))
  have ch : Disjoint C H := dis (fun _ z=>z.1)
  have ce : Disjoint C E := dis (fun _ z=>z.1)
  have hi := stable_subset μ (col 1) hm (fun _ z=>z.1)
  have ei := stable_subset μ (col 1) em (fun _ z=>z.1)
  have eMass : μ.real E=a := equal_colour_slices μ wm wb sy tr c col alpha reg 1 0 _ (measurableSet_singleton t)
  have hMass : μ.real H=h := equal_colour_tails μ wm wb sy tr c col alpha reg t 1 0
  have cm : μ.real C=1/3 := three_colour_masses μ c col alpha 0
  let base : MeasSet X := ⟨C∪H,(mc 0).union hm⟩
  have mb : μ.real base.val=1/3+h := by change μ.real (C∪H)=_;rw [measureReal_union ch hm,cm,hMass]
  have budget := single_bill μ wm wb sy base ⟨E,em⟩ (disjoint_union_left.mpr ⟨ce,he⟩) ei k0 k1
    (by change μ.real base.val+k*μ.real E=1/2;rw [mb,eMass];linarith only [quota])
  let L := S 0 (Iic t)
  let HH := S 0 (Ioi t)
  have full : L ∪ HH=C := by
    ext x;constructor
    · rintro (l|r)
      · exact l.1
      · exact r.1
    · intro cx
      rcases le_or_gt (degree (μ.restrict (block c (0+1))) W x) t with l|r
      · exact Or.inl ⟨cx,l⟩
      · exact Or.inr ⟨cx,r⟩
  have dd : Disjoint L HH := disjoint_left.mpr fun _ l r=>(show _≤t from l.2).not_gt r.2
  have left := (ordered_colour_rectangles μ wm wb sy tr c col alpha reg 0 (Iic t) (Ioi t)
    measurableSet_Iic measurableSet_Ioi (fun _ l _ r=>lt_of_le_of_lt l r)).2
  have zero := rectangle_bill_from_value μ wm wb (sm 0 measurableSet_Iic) hm left
  have inside := prefix_rectangle μ wm wb sy tr c col alpha reg t 0
  have price : rectangleBill μ W C H=h^2/2 := by
    rw [←full,rectangle_union_left μ wm wb dd (sm 0 measurableSet_Ioi),zero]
    simpa only [mul_zero,zero_add] using inside
  have p := enlarge_cost μ wm wb sy ⟨C,mc 0⟩ ⟨H,hm⟩ ch hi
  change rectangleBill μ W base.val base.val/2=rectangleBill μ W C C/2+rectangleBill μ W H C at p
  rw [rectangle_independent μ (col 0),rectangle_reverse μ sy C H,price,zero_div,zero_add] at p
  have no : rectangleValue μ W H E 0 := (col 1).2.mono fun _ val l r=>val l.1 r.1
  have free := rectangle_bill_from_value μ wm wb hm em no
  have other : rectangleBill μ W C E=a*(1/3-t) := by
    rw [rectangle_reverse μ sy E C,←eMass]
    apply rectangle_bill_constant μ wm wb em
    filter_upwards [three_colour_degrees μ wm wb c col reg] with x row
    intro xt
    have xi : c x=1 := xt.1
    rw [xi] at row
    have val : degree (μ.restrict (block c (1+1))) W x=t := xt.2
    rw [val] at row
    change t+degree (μ.restrict C) W x=1/3 at row
    linarith only [row]
  change kernelBeta μ W≤rectangleBill μ W base.val base.val/2+k*rectangleBill μ W (C∪H) E at budget
  rw [p,rectangle_union_left μ wm wb ch hm,other,free,mul_zero,mul_zero,add_zero] at budget
  by_cases positive : 0<a
  · have half := (tied_colour_half_mass μ wm wb sy tr c col alpha reg t positive).1
    have parts := colour_partition μ W c 0 t
    have all := three_colour_masses μ c col alpha 0
    rw [←parts.1,measureReal_union parts.2.2 (sm 0 measurableSet_Ioi),
      measureReal_union parts.2.1 (sm 0 (measurableSet_singleton t))] at all
    change μ.real (S 0 (Iio t))+a+h=1/3 at all
    have eq : 1/3-t=h+a/2 := by linarith only [half,all]
    rw [eq] at budget
    have sq := congrArg (fun u : ℝ=>u^2/2) quota
    nlinarith only [budget,sq]
  · have az : a=0 := le_antisymm (le_of_not_gt positive) measureReal_nonneg
    rw [az] at budget quota ⊢
    simp only [mul_zero,zero_mul,add_zero,sub_zero,zero_div] at budget quota ⊢
    rw [quota] at budget;norm_num at budget ⊢;exact budget
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.rectangle_bill_from_value
#print axioms SparseHalfSuite.Graphon.prefix_half_purchase
