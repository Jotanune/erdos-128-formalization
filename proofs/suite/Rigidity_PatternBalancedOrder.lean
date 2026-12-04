import Rigidity_PatternBalanced
import Rigidity_PatternOrder
import Rigidity_ColourDegrees
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

def outDegree (C : PatternTriangle J m) (μ : Measure X) (W : X×X→ℝ) (B : J→Set X)
    (i : Fin 3) := degree (μ.restrict (C.part B (i+1))) W

theorem balanced_descends (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (B : J→Set X) {b : ℝ} (mass : ∀ i,μ.real (C.part B i)=b)
    (rows : ∀ i,∀ᵐ x ∂μ,x∈C.part B i → C.outDegree μ W B i x+degree (μ.restrict (C.part B (i+2))) W x=b)
    (i : Fin 3) :
    ∀ᵐ p ∂(μ.prod μ),p.1∈C.part B i → 0<W p → C.outDegree μ W B (i+1) p.2≤C.outDegree μ W B i p.1 := by
  have shift : i+1+1=i+2 := (by decide : ∀ j : Fin 3,j+1+1=j+2) i
  filter_upwards [restricted_edge_degrees μ wm wb triangle (C.part B (i+2)),Measure.quasiMeasurePreserving_fst.ae (rows i)] with p adj row
  intro hp edge
  have bound:=adj edge
  rw [mass] at bound
  change degree (μ.restrict (C.part B (i+1+1))) W p.2≤_
  rw [shift]
  linarith only [bound,row hp]

theorem distinct_levels (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (H : Fin 3→X→ℝ)
    (down : ∀ i,∀ᵐ p ∂(μ.prod μ),p.1∈C.part B i → 0<W p → H (i+1) p.2≤H i p.1) (i : Fin 3) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈C.part B i → y∈C.part B (i+1) →
      (H (i+1) y<H i x → W (x,y)=1) ∧ (H i x<H (i+1) y → W (x,y)=0) := by
  have ok:=ae_all_iff.mpr down
  have fwd:=Measure.ae_ae_of_ae_prod ok
  have rev:=Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae ok)
  have sym:=Measure.ae_ae_of_ae_prod sy
  have maxrows:=maximal_row_neighbours μ wm wb sy triangle regular
  have bin:=Measure.ae_ae_of_ae_prod (independence_degree_saturation μ wm wb triangle regular).2
  have common:=C.third_vertex μ B stable size cover i
  have adv : i+1+1=i+2 := (by decide : ∀ j : Fin 3,j+1+1=j+2) i
  have back : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
  filter_upwards [maxrows,bin,fwd,rev,sym,common] with x mx bx fx rx sx cx
  filter_upwards [mx,bx,fx,cx,fwd] with y my byx xy triple fy
  intro hx hy
  constructor
  · intro order
    by_cases edge : 0<W (x,y)
    · exact byx.trans (indicator_of_mem (show (x,y)∈edges W from edge) _)
    have absent:=le_antisymm (not_lt.mp edge) (wb _).1
    have positive:=my absent
    have zero : degree (μ.restrict (neighbours W x)) W y=0 := by
      apply integral_eq_zero_of_ae
      apply (ae_restrict_iff' (measurable_prodMk_left (measurable_edges wm) : MeasurableSet (neighbours W x))).mpr
      filter_upwards [rx,sx,fy,triple hx hy] with z revEdge eq forEdge loc
      intro xz
      by_contra nz
      have yz : 0<W (y,z) := lt_of_le_of_ne (wb _).1 (Ne.symm nz)
      have zx : 0<W (z,x) := eq ▸ (show 0<W (x,z) from xz)
      have a:=forEdge (i+1)
      have b:=revEdge (i+2)
      simp only [adv,back,Prod.swap] at a b
      exact order.not_ge ((b (loc xz yz) zx).trans (a hy yz))
    exact False.elim (positive.ne' zero)
  · intro ord
    exact le_antisymm (le_of_not_gt (fun edge=>ord.not_ge (xy i hx edge))) (wb _).1
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.balanced_descends
#print axioms SparseHalfSuite.Graphon.PatternTriangle.distinct_levels
