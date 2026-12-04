import Rigidity_ScoreBands
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem band_rows (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (F : Fin 3→Set X) (fm : ∀ i,MeasurableSet (F i))
    (d : Fin 3→X→ℝ) (cost : ∀ i,d i=degree (μ.restrict (F (i+1))) W) {b : ℝ}
    (rows : ∀ i,∀ᵐ x ∂μ,x∈F i → d i x+degree (μ.restrict (F (i+2))) W x=b)
    (law : ∀ i j,Measure.map (d i) (μ.restrict (F i))=Measure.map (d j) (μ.restrict (F j)))
    (order : OrderedParts μ W F d) (i : Fin 3) (t : ℝ) :
    let S:=scoreBand F d
    ∀ᵐ x ∂μ,x∈S i {t} →
      degree (μ.restrict (S (i+1) {t})) W x=t-μ.real (S 0 (Iio t)) ∧
      degree (μ.restrict (S (i+2) {t})) W x=b-t-μ.real (S 0 (Ioi t)) := by
  intro S
  have dm i : Measurable (d i):=cost i ▸ measurable_degree _ wm
  have sm j {B : Set ℝ} (m : MeasurableSet B):=band_measurable F d fm dm j m
  have lt1 : ∀ a∈Iio t,∀ b∈({t} : Set ℝ),a<b := by intro a ha b hb;exact (show b=t from hb).symm ▸ ha
  have lt2 : ∀ a∈({t} : Set ℝ),∀ b∈Ioi t,a<b := by intro a ha b hb;exact (show a=t from ha).symm ▸ hb
  have left j:=band_rectangles μ wm F d fm dm order j _ _ measurableSet_Iio (measurableSet_singleton _) lt1
  have right j:=band_rectangles μ wm F d fm dm order j _ _ (measurableSet_singleton _) measurableSet_Ioi lt2
  have next : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
  have backL:=(left (i+2)).2
  have backH:=(right (i+2)).1
  rw [next] at backL backH
  have outL:=rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+1) measurableSet_Iio) (left i).1
  have outH:=rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+1) measurableSet_Ioi) (right i).2
  have inL:=rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+2) measurableSet_Iio) (rectangle_value_swap μ sy backL)
  have inH:=rectangle_value_degree μ wm (sm i (measurableSet_singleton _)) (sm (i+2) measurableSet_Ioi) (rectangle_value_swap μ sy backH)
  filter_upwards [rows i,outL,outH,inL,inH] with x row ol oh il ih
  intro xt
  have value : d i x=t:=xt.2
  have total:=row xt.1
  rw [value] at total
  have od : degree (μ.restrict (F (i+1))) W x=t:=cost i ▸ value
  have first:=band_degree_split μ wm wb F d fm dm (i+1) t x
  have second:=band_degree_split μ wm wb F d fm dm (i+2) t x
  have eL:=band_law μ F d dm law (i+1) 0 (Iio t) measurableSet_Iio
  have eH:=band_law μ F d dm law (i+2) 0 (Ioi t) measurableSet_Ioi
  dsimp only at first second
  rw [ol xt,oh xt,mul_one,mul_zero,add_zero,eL,od] at first
  rw [il xt,ih xt,mul_zero,mul_one,zero_add,eH] at second
  exact ⟨by linarith only [first],by linarith only [second,total]⟩

theorem band_atom_half (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (F : Fin 3→Set X) (fm : ∀ i,MeasurableSet (F i)) (d : Fin 3→X→ℝ) (cost : ∀ i,d i=degree (μ.restrict (F (i+1))) W)
    {b : ℝ} (mass : ∀ i,μ.real (F i)=b) (rows : ∀ i,∀ᵐ x ∂μ,x∈F i → d i x+degree (μ.restrict (F (i+2))) W x=b)
    (law : ∀ i j,Measure.map (d i) (μ.restrict (F i))=Measure.map (d j) (μ.restrict (F j))) (order : OrderedParts μ W F d) (t : ℝ) :
    let S:=scoreBand F d
    let a:=μ.real (S 0 {t})
    0<a → t=μ.real (S 0 (Iio t))+a/2 ∧ ∀ i,∀ᵐ x ∂μ,x∈S i {t} →
      degree (μ.restrict (S (i+1) {t})) W x=a/2 ∧ degree (μ.restrict (S (i+2) {t})) W x=a/2 := by
  intro S a ap
  let l:=μ.real (S 0 (Iio t))
  let h:=μ.real (S 0 (Ioi t))
  have dm i : Measurable (d i):=cost i ▸ measurable_degree _ wm
  have sm j {B : Set ℝ} (m : MeasurableSet B):=band_measurable F d fm dm j m
  have atom (i : Fin 3) : μ.real (S i {t})=a:=band_law μ F d dm law i 0 _ (measurableSet_singleton t)
  obtain ⟨parts,ds,de⟩:=band_parts F d 0 t
  have total:=mass 0
  rw [←parts,measureReal_union de (sm 0 measurableSet_Ioi),measureReal_union ds (sm 0 (measurableSet_singleton t))] at total
  change l+a+h=b at total
  have row i:=band_rows μ wm wb sy F fm d cost rows law order i t
  have out : rectangleBill μ W (S 0 {t}) (S 1 {t})=a*(t-l) := by
    rw [←atom 0];exact rectangle_bill_constant μ wm wb (sm 0 (measurableSet_singleton t)) ((row 0).mono fun _ v inside=>(v inside).1)
  have inc : rectangleBill μ W (S 1 {t}) (S 0 {t})=a*(b-t-h) := by
    rw [←atom 1];exact rectangle_bill_constant μ wm wb (sm 1 (measurableSet_singleton t)) ((row 1).mono fun _ v inside=>(v inside).2)
  have same:=mul_left_cancel₀ ap.ne' (out.symm.trans ((rectangle_reverse μ sy _ _).trans inc))
  have om : t-l=a/2:=by linarith only [total,same]
  have im : b-t-h=a/2:=by linarith only [same,om]
  exact ⟨by linarith only [om],fun i=>(row i).mono fun _ v inside=>⟨(v inside).1.trans om,(v inside).2.trans im⟩⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.band_rows
#print axioms SparseHalfSuite.Graphon.band_atom_half
