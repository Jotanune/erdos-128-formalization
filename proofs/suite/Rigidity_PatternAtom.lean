import Rigidity_AtomHexagon
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem zero_surplus_hexagon (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (weights : ∀ j,μ.real (B j)=1/3)
    (two : 2≤m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (positive : ∀ i,0<μ.real (C.part B i)) (zero : (∑ i,C.slack μ W B i)=0) (t : ℝ) :
    let F:=C.part B
    let d:=C.outDegree μ W B
    let S i:=scoreBand F d i {t}
    let a:=μ.real (S 0)
    0<a → t=μ.real (scoreBand F d 0 (Iio t))+a/2 ∧ Nonempty (AtomHexagon μ W S (a/2)) := by
  intro F d S a pos
  obtain ⟨mass,_,rows,law,order⟩:=C.zero_surplus_order μ wm wb sy triangle regular alpha B stable weights two size cover positive zero
  have st i:=C.part_stable μ B stable (by omega) i
  have fm (i : Fin 3):MeasurableSet (F i):=(st i).1
  have dm (i : Fin 3):Measurable (d i):=measurable_degree _ wm
  have stableS (i : Fin 3):stableSet μ W (S i):=stable_subset μ (st i) (band_measurable F d fm dm i (measurableSet_singleton t)) Set.inter_subset_left
  have sizeS (i : Fin 3) : μ.real (S i)=a:=band_law μ F d dm law i 0 _ (measurableSet_singleton t)
  obtain ⟨price,inner⟩:=band_atom_half μ wm wb sy F fm d (fun _=>rfl) mass rows law order t pos
  have bin:=(independence_degree_saturation μ wm wb triangle (regular.mono fun _ eq=>eq.trans alpha.symm)).2
  exact ⟨price,tied_atom_hexagon μ wm wb sy triangle bin S stableS (half_pos pos)
    (fun i=>by rw [sizeS];ring) inner⟩
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.zero_surplus_hexagon
