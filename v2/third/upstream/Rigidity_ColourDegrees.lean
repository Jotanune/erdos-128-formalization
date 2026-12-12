import Rigidity_ThirdMaximalRows
import Rigidity_KernelHighRegion
import Rigidity_KernelFiniteMoments
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem three_colour_masses (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3) :
    ∀ i,μ.real (block c i)=1/3 := by
  have sm := finite_label_integral μ c (fun i=>(col i).1) (fun _=>1)
  simp [Fin.sum_univ_three] at sm
  have bound i := (independent_le_alpha μ (col i)).trans_eq alpha
  change 1=μ.real (block c 0)+μ.real (block c 1)+μ.real (block c 2) at sm
  intro i;fin_cases i
  · change μ.real (block c 0)=1/3;linarith only [sm,bound 0,bound 1,bound 2]
  · change μ.real (block c 1)=1/3;linarith only [sm,bound 0,bound 1,bound 2]
  · change μ.real (block c 2)=1/3;linarith only [sm,bound 0,bound 1,bound 2]

/-- At almost every vertex the two cyclic colour degrees add up to the
entire degree. Its own colour is independent, including zero-weight rows. -/
theorem three_colour_degrees (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) :
    let d i := degree (μ.restrict (block c i)) W
    ∀ᵐ x ∂μ, d (c x+1) x + d (c x+2) x=1/3 := by
  intro d
  have zero i : ∀ᵐ x ∂μ,c x=i → d i x=0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (col i).2] with x row
    intro hx
    apply integral_eq_zero_of_ae
    apply (ae_restrict_iff' (col i).1).mpr
    exact row.mono fun y facts hy=>facts hx hy
  filter_upwards [ae_all_iff.mpr zero,regular] with x off row
  have sm := occupation_total μ c (fun i=>(col i).1)
    (bounded_integrable μ (wm.comp measurable_prodMk_left) (fun y=>wb (x,y)))
  rw [Fin.sum_univ_three] at sm
  change d 0 x+d 1 x+d 2 x=degree μ W x at sm
  have self := off (c x) rfl
  generalize eq : c x=i at self ⊢
  fin_cases i
  · change d 0 x=0 at self;change d 1 x+d 2 x=1/3;linarith only [sm,row,self]
  · change d 1 x=0 at self;change d 2 x+d 0 x=1/3;linarith only [sm,row,self]
  · change d 2 x=0 at self;change d 0 x+d 1 x=1/3;linarith only [sm,row,self]

/-- On an oriented edge the outgoing degree cannot increase, because the
two neighbourhoods in the third colour are disjoint up to null sets. -/
theorem oriented_colour_edge (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) :
    let d i := degree (μ.restrict (block c i)) W
    let φ x := d (c x+1) x
    ∀ᵐ p ∂(μ.prod μ),c p.2=c p.1+1 → 0<W p → φ p.2≤φ p.1 := by
  intro d φ
  have masses := three_colour_masses μ c col alpha
  have deg := three_colour_degrees μ wm wb c col regular
  have common := ae_all_iff.mpr (fun i : Fin 3=>restricted_edge_degrees μ wm wb triangle (block c i))
  filter_upwards [common,Measure.quasiMeasurePreserving_fst.ae deg] with p both dx
  intro next edge
  have bill := both (c p.1+2) edge
  rw [masses] at bill
  change d (c p.1+2) p.1+d (c p.1+2) p.2≤1/3 at bill
  change d (c p.2+1) p.2≤d (c p.1+1) p.1
  rw [next,show c p.1+1+1=c p.1+2 from (by decide : ∀ i : Fin 3,i+1+1=i+2) _]
  linarith only [bill,dx]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_colour_masses
#print axioms SparseHalfSuite.Graphon.three_colour_degrees
#print axioms SparseHalfSuite.Graphon.oriented_colour_edge
