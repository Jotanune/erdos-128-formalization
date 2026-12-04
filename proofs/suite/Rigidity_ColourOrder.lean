import Rigidity_ColourDegrees
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At distinct outgoing degrees maximality decides both adjacencies:
a missing forward edge would give a two-edge return path in the third colour. -/
theorem oriented_colour_order (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (tr : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (c : X→Fin 3)
    (col : ∀ i,stableSet μ W (block c i)) (alpha : kernelAlpha μ W=1/3)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) :
    let φ x := degree (μ.restrict (block c (c x+1))) W x
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ,c y=c x+1 →
    (φ y<φ x → W (x,y)=1) ∧ (φ x<φ y → W (x,y)=0) := by
  intro φ
  have reg := regular.mono fun _ h=>h.trans alpha.symm
  have maxrows := maximal_row_neighbours μ wm wb sy tr reg
  have edges₁ := oriented_colour_edge μ wm wb tr c col alpha regular
  have edges₂ := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae edges₁
  have binary := Measure.ae_ae_of_ae_prod (independence_degree_saturation μ wm wb tr reg).2
  have no := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr (fun i=>(col i).2))
  have forwardRows := Measure.ae_ae_of_ae_prod edges₁
  have rev := Measure.ae_ae_of_ae_prod edges₂
  have sym := Measure.ae_ae_of_ae_prod sy
  filter_upwards [maxrows,forwardRows,rev,binary,no,sym] with x mx fx rx bx nx sx
  filter_upwards [mx,fx,bx,forwardRows,no] with y my fy byx fz nz
  intro next
  constructor
  · intro decreasing
    by_cases edge : 0<W (x,y)
    · exact byx.trans (indicator_of_mem (show (x,y)∈edges W from edge) _)
    have absent := le_antisymm (not_lt.mp edge) (wb _).1
    have common := my absent
    have zero : degree (μ.restrict (neighbours W x)) W y=0 := by
      apply integral_eq_zero_of_ae
      apply (ae_restrict_iff' (show MeasurableSet (neighbours W x) from measurable_prodMk_left (measurable_edges wm))).mpr
      filter_upwards [rx,nx,sx,fz,nz] with z zx xmono xz yz ymono
      intro hxz
      by_contra h
      have eyz : 0<W (y,z) := lt_of_le_of_ne (wb _).1 (Ne.symm h)
      have exz : 0<W (x,z) := hxz
      have ezx : 0<W (z,x) := xz ▸ exz
      have za : c z ≠ c x := fun same=>exz.ne' (xmono (c x) rfl same)
      have zb : c z ≠ c y := fun same=>eyz.ne' (ymono (c y) rfl same)
      have around : c z=c y+1 ∧ c x=c z+1 := by
        have cycle : ∀ i j k : Fin 3,k≠i → k≠j → j=i+1 → k=j+1 ∧ i=k+1 := by decide
        exact cycle _ _ _ za zb next
      have a : φ z≤φ y := yz around.1 eyz
      have b : φ x≤φ z := zx around.2 ezx
      exact decreasing.not_ge (b.trans a)
    exact False.elim (common.ne' zero)
  · intro increasing
    exact le_antisymm (le_of_not_gt (fun edge=>increasing.not_ge (fy next edge))) (wb _).1
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.oriented_colour_order
