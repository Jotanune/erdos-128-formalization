import Rigidity_KernelDegrees
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def commonDegree (μ : Measure X) (W : X × X → ℝ) (p : X × X) :=
  ∫ z,W (p.1,z)*W (p.2,z) ∂μ

def codegreeError (μ : Measure X) (W : X × X → ℝ) (c D : ℝ) (p : X × X) :=
  (1-W p)*(commonDegree μ W p-c)^2*(commonDegree μ W p-D)^2

theorem common_measurable (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) : Measurable (commonDegree μ W) := by
  let g (q : (X×X)×X) := W (q.1.1,q.2)*W (q.1.2,q.2)
  have hg : Measurable g := (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem common_range (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1) (p : X×X) : commonDegree μ W p∈Icc 0 1 := by
  have cap z : W (p.1,z)*W (p.2,z)∈Icc 0 1 :=
    ⟨mul_nonneg (hw _).1 (hw _).1,(mul_le_of_le_one_left (hw _).1 (hw _).2).trans (hw _).2⟩
  have int := bounded_integrable μ ((hm.comp (measurable_const.prodMk measurable_id)).mul
    (hm.comp (measurable_const.prodMk measurable_id))) cap
  refine ⟨integral_nonneg (fun z=>(cap z).1),?_⟩
  simpa [integral_const] using integral_mono int (integrable_const (1:ℝ)) (fun z=>(cap z).2)

theorem defects_vanish (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (hw : ∀ p,W p∈Icc 0 1) {c D : ℝ} (c0 : 0<c) (cD : c<D) (D1 : D<1/2)
    (reg : (∫ x,(degree μ W x-D)^2 ∂μ)=0)
    (cod : (∫ p,codegreeError μ W c D p ∂(μ.prod μ))=0)
    (tri : (∫ p,triangleTerm W p ∂((μ.prod μ).prod μ))=0) :
    (∀ᵐ x ∂μ,degree μ W x=D) ∧ ∀ᵐ p ∂(μ.prod μ),
      (W p=0 ∧ (commonDegree μ W p=c ∨ commonDegree μ W p=D)) ∨
      (W p=1 ∧ commonDegree μ W p=0) := by
  have bounds {x a : ℝ} (hx : x∈Icc 0 1) (ha : a∈Icc 0 1) : (x-a)^2∈Icc 0 1 := by
    refine ⟨sq_nonneg _,?_⟩
    nlinarith only [mul_nonneg (show 0≤1+(x-a) by linarith [hx.1,ha.2])
      (show 0≤1-(x-a) by linarith [hx.2,ha.1])]
  have cb : c∈Icc (0:ℝ) 1 := ⟨c0.le,by linarith⟩
  have db : D∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have deg i : degree μ W i∈Icc 0 1 := by simpa using degree_range μ hm hw i
  have md := measurable_degree μ hm
  have mc := common_measurable μ hm
  have ri := bounded_integrable μ ((md.sub measurable_const).pow_const 2) (fun x=>bounds (deg x) db)
  have crange p := common_range μ hm hw p
  have prod {a b : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) : a*b∈Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  have ec p : codegreeError μ W c D p∈Icc 0 1 := prod (prod ⟨by linarith [(hw p).2],by linarith [(hw p).1]⟩
    (bounds (crange p) cb)) (bounds (crange p) db)
  have me : Measurable (codegreeError μ W c D) :=
    (((measurable_const.sub hm).mul ((mc.sub measurable_const).pow_const 2)).mul ((mc.sub measurable_const).pow_const 2))
  have aeR := (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg (degree μ W x-D)) ri).mp reg
  have aeC := (integral_eq_zero_iff_of_nonneg (fun p=>(ec p).1) (bounded_integrable _ me ec)).mp cod
  refine ⟨?_,?_⟩
  · filter_upwards [aeR] with x hx;change (degree μ W x-D)^2=0 at hx;nlinarith only [hx]
  · filter_upwards [aeC,disjoint_neighbors μ hm hw tri] with p hp apart
    change (1-W p)*(commonDegree μ W p-c)^2*(commonDegree μ W p-D)^2=0 at hp
    have choices : W p=1 ∨ commonDegree μ W p=c ∨ commonDegree μ W p=D := by
      rcases mul_eq_zero.mp hp with fst|snd
      · rcases mul_eq_zero.mp fst with zero|zero
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by nlinarith only [zero]))
      · exact Or.inr (Or.inr (by nlinarith only [snd]))
    by_cases edge : 0<W p
    · have code : commonDegree μ W p=0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [apart edge] with z hz
        by_cases hit : 0<W (p.1,z)
        · have zz := le_antisymm (not_lt.mp (fun h=>hz ⟨hit,h⟩)) (hw (p.2,z)).1
          simp [zz]
        · simp [le_antisymm (not_lt.mp hit) (hw (p.1,z)).1]
      exact Or.inr ⟨choices.resolve_right (fun h=>by rcases h with t|t <;> linarith),code⟩
    · have zero := le_antisymm (not_lt.mp edge) (hw p).1
      exact Or.inl ⟨zero,choices.resolve_left (by linarith)⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.common_measurable
#print axioms SparseHalfSuite.Graphon.common_range
#print axioms SparseHalfSuite.Graphon.defects_vanish

