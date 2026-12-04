import Rigidity_ColourLaw
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- A quota on a measurable colour can always be filled by its strict upper
tail and one common fraction of the threshold atom. Zero atom mass is allowed. -/
theorem fill_upper_quota (μ : Measure X) [IsFiniteMeasure μ] {D : Set X} (dm : MeasurableSet D)
    {g : X→ℝ} (gm : Measurable g) (bounded : ∀ x,g x∈Icc 0 1)
    {m : ℝ} (mp : 0<m) (room : m≤μ.real D) :
    ∃ t k : ℝ,0≤k ∧ k≤1 ∧ μ.real (D ∩ g ⁻¹' Ioi t)+k*μ.real (D ∩ g ⁻¹' {t})=m := by
  let f x := 2-g x
  have fm : Measurable f := measurable_const.sub gm
  let ν := Measure.map f (μ.restrict D)
  have push (S : Set ℝ) (s : MeasurableSet S) : ν.real S=μ.real (D ∩ f ⁻¹' S) := by
    change ((Measure.map f (μ.restrict D)) S).toReal=_
    rw [Measure.map_apply fm s,Measure.restrict_apply (fm s),inter_comm];rfl
  have empty : f ⁻¹' Iic 0=∅ := by
    ext x;change 2-g x≤0 ↔ False;constructor
    · intro h;linarith only [h,(bounded x).2]
    · exact False.elim
  have full : f ⁻¹' Iic 2=univ := by
    ext x;change 2-g x≤2 ↔ True;exact iff_true_intro (by linarith only [(bounded x).1])
  have e : ν.real (Iic 0)=0 := by rw [push _ measurableSet_Iic,empty];simp
  have w : m≤ν.real (Iic 2) := by rw [push _ measurableSet_Iic,full,inter_univ];exact room
  obtain ⟨p,_,_,short,long⟩ := purchase_quantile ν e mp w
  let t := 2-p
  have less : f ⁻¹' Iio p=g ⁻¹' Ioi t := by ext x;change 2-g x<p ↔ 2-p<g x;constructor <;> intro z <;> linarith
  have split : D ∩ f ⁻¹' Iic p=(D ∩ g ⁻¹' Ioi t) ∪ (D ∩ g ⁻¹' {t}) := by
    ext x;constructor
    · intro z
      rcases lt_or_eq_of_le (show 2-g x≤p from z.2) with l|eq
      · exact Or.inl ⟨z.1,(show t<g x by dsimp [t];linarith only [l])⟩
      · exact Or.inr ⟨z.1,(show g x=t by dsimp [t];linarith only [eq])⟩
    · rintro (l|eq)
      · exact ⟨l.1,(show 2-g x≤p by have v : 2-p<g x := l.2;linarith only [v])⟩
      · exact ⟨eq.1,(show 2-g x≤p by have v : g x=2-p := eq.2;linarith only [v])⟩
  let h := μ.real (D ∩ g ⁻¹' Ioi t)
  let a := μ.real (D ∩ g ⁻¹' {t})
  have dis : Disjoint (D ∩ g ⁻¹' Ioi t) (D ∩ g ⁻¹' {t}) :=
    disjoint_left.mpr fun _ l eq=>(show t<_ from l.2).ne' (show _=t from eq.2)
  rw [push _ measurableSet_Iio,less] at short
  rw [push _ measurableSet_Iic,split,measureReal_union dis (dm.inter (gm (measurableSet_singleton t)))] at long
  change h≤m at short;change m≤h+a at long
  by_cases ap : 0<a
  · refine ⟨t,(m-h)/a,div_nonneg (sub_nonneg.mpr short) ap.le,(div_le_one ap).mpr (by linarith only [long]),?_⟩
    change h+((m-h)/a)*a=m;rw [div_mul_cancel₀ _ ap.ne'];ring
  · refine ⟨t,0,le_rfl,zero_le_one,?_⟩
    change h+0*a=m;linarith only [short,long,le_of_not_gt ap]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fill_upper_quota
