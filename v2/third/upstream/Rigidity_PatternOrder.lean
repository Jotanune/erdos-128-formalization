import Rigidity_PatternTriple
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem third_vertex (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) (i : Fin 3) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈C.part B i → y∈C.part B (i+1) →
      ∀ᵐ z ∂μ,0<W (x,z) → 0<W (y,z) → z∈C.part B (i+2) := by
  obtain ⟨_,card,off⟩:=finite_pattern_cover μ B stable m cover
  have rows:=Measure.ae_ae_of_ae_prod off
  have ij:=C.apart i (i+1) ((by decide : ∀ i : Fin 3,i≠i+1) i)
  have ik:=C.apart i (i+2) ((by decide : ∀ i : Fin 3,i≠i+2) i)
  have jk:=C.apart (i+1) (i+2) ((by decide : ∀ i : Fin 3,i+1≠i+2) i)
  have comp:=opposite_pattern size (C.size i) (C.size (i+1)) (C.size (i+2)) ij ik jk
  filter_upwards [rows] with x rx
  filter_upwards [rows] with y ry
  intro hx hy
  filter_upwards [rx,ry,card] with z zx zy cz
  intro ex ey
  have dx:=zx ex;have dy:=zy ey
  change Disjoint (membershipPattern B x) (membershipPattern B z) at dx
  change Disjoint (membershipPattern B y) (membershipPattern B z) at dy
  rw [show membershipPattern B x=C.shape i from hx] at dx
  rw [show membershipPattern B y=C.shape (i+1) from hy] at dy
  exact (opposite_pattern size (C.size i) (C.size (i+1)) cz ij dx dy).trans comp.symm

/-- All cross-colour entries are determined by the two integer levels.
A missing forward edge forces a return path through the third pattern. -/
theorem ordered_interfaces (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j))
    (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (H : Fin 3→X→ℤ)
    (down : ∀ i,∀ᵐ p ∂(μ.prod μ),p.1∈C.part B i → p.2∈C.part B (i+1) →
          0<W p → H (i+1) p.2<H i p.1) (i : Fin 3) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ,x∈C.part B i → y∈C.part B (i+1) →
      W (x,y)=(if H (i+1) y<H i x then 1 else 0) := by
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
  by_cases order : H (i+1) y<H i x
  · rw [if_pos order]
    by_cases edge : 0<W (x,y)
    · exact byx.trans (indicator_of_mem (show (x,y)∈edges W from edge) _)
    have absent := le_antisymm (not_lt.mp edge) (wb _).1
    have positive:=my absent
    have zero : degree (μ.restrict (neighbours W x)) W y=0 := by
      apply integral_eq_zero_of_ae
      apply (ae_restrict_iff' (measurable_prodMk_left (measurable_edges wm) : MeasurableSet (neighbours W x))).mpr
      filter_upwards [rx,sx,fy,triple hx hy] with z revEdge eq forEdge loc
      intro xz
      by_contra nz
      have yz : 0<W (y,z) := lt_of_le_of_ne (wb _).1 (Ne.symm nz)
      have zx : 0<W (z,x) := eq ▸ (show 0<W (x,z) from xz)
      have hz:=loc xz yz
      have a:=forEdge (i+1)
      have b:=revEdge (i+2)
      simp only [adv,back,Prod.swap] at a b
      exact (lt_asymm order ((b hz hx zx).trans (a hy hz yz)))
    exact False.elim (positive.ne' zero)
  · rw [if_neg order];exact le_antisymm (le_of_not_gt (fun edge=>order (xy i hx hy edge))) (wb _).1
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.third_vertex
#print axioms SparseHalfSuite.Graphon.PatternTriangle.ordered_interfaces
