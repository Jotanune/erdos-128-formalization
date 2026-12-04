import Rigidity_PatternBalancedOrder
import Rigidity_ColourLaw
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]
namespace PatternTriangle
variable {m : ℕ}

theorem balanced_pushforward (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (pos : 0<m) {b : ℝ} (mass : ∀ i,μ.real (C.part B i)=b)
    (caps : ∀ i,localAlpha μ W (C.pair B i)=b)
    (down : ∀ i,∀ᵐ p ∂(μ.prod μ),p.1∈C.part B i → 0<W p → C.outDegree μ W B (i+1) p.2≤C.outDegree μ W B i p.1) :
    ∀ i j,Measure.map (C.outDegree μ W B i) (μ.restrict (C.part B i))=Measure.map (C.outDegree μ W B j) (μ.restrict (C.part B j)) := by
  let F:=C.part B
  let d:=C.outDegree μ W B
  let ν i:=Measure.map (d i) (μ.restrict (F i))
  have dm i : Measurable (d i):=measurable_degree _ wm
  have st i:=C.part_stable μ B stable pos i
  have high (t : ℝ) :
      ∀ i j,μ.real (F i∩{x | t<d i x})=μ.real (F j∩{x | t<d j x}) := by
    let H i:=F i∩{x | t<d i x}
    let L i:=F i \ H i
    have hm i : MeasurableSet (H i):=(st i).1.inter (measurableSet_lt measurable_const (dm i))
    have lm i : MeasurableSet (L i):=(st i).1.diff (hm i)
    have inside {i : Fin 3} {S : Set X} (sub : S⊆F i) : noEdges μ W S S :=
      (st i).2.mono fun _ h h₁ h₂=>(h (sub h₁) (sub h₂)).le.not_gt
    have descend (i : Fin 3) : μ.real (H (i+1))≤μ.real (H i) := by
      have cross : noEdges μ W (L i) (H (i+1)) := by
        filter_upwards [down i] with p edge
        intro x y adj
        exact x.2 ⟨x.1,lt_of_lt_of_le y.2 (edge x.1 adj)⟩
      have ind:=independent_union μ (fun p=>(wb p).1) (lm i) (hm (i+1))
        (inside (i:=i) (fun _ z=>z.1)) cross (noEdges_swap μ sy cross) (inside (i:=i+1) (fun _ z=>z.1))
      have sub : L i∪H (i+1)⊆C.pair B (i+2) := by
        unfold pair
        rw [(by decide : ∀ j : Fin 3,j+2+1=j) i,(by decide : ∀ j : Fin 3,j+2+2=j+1) i]
        exact Set.union_subset_union (fun _ z=>z.1) (fun _ z=>z.1)
      have cap:=(local_part_le μ ind sub).trans_eq (caps _)
      have ap:=C.parts_disjoint B pos ((by decide : ∀ j : Fin 3,j≠j+1) i)
      have ds : Disjoint (L i) (H (i+1)):=Set.disjoint_left.mpr fun _ l h=>Set.disjoint_left.mp ap l.1 h.1
      rw [measureReal_union ds (hm _)] at cap
      change μ.real (F i \ H i)+_≤b at cap
      rw [measureReal_diff (show H i⊆F i from Set.inter_subset_left) (hm i) (measure_ne_top μ _),mass] at cap
      linarith only [cap]
    have a:=descend 0;have b':=descend 1;have c:=descend 2
    change μ.real (H 1)≤μ.real (H 0) at a
    change μ.real (H 2)≤μ.real (H 1) at b'
    change μ.real (H 0)≤μ.real (H 2) at c
    have eq (i : Fin 3) : μ.real (H i)=μ.real (H 0) := by
      fin_cases i
      · rfl
      · change μ.real (H 1)=_;linarith only [a,b',c]
      · change μ.real (H 2)=_;linarith only [a,b',c]
    exact fun i j=>(eq i).trans (eq j).symm
  have read (k : Fin 3) (S : Set ℝ) (ms : MeasurableSet S) :
      (ν k).real S=μ.real (F k∩d k ⁻¹' S) := by
    change ((Measure.map (d k) (μ.restrict (F k))) S).toReal=_
    rw [Measure.map_apply (dm k) ms,Measure.restrict_apply (dm k ms),inter_comm];rfl
  have full k : (ν k).real univ=b := by rw [read _ _ MeasurableSet.univ];simpa using mass k
  intro i j
  change ν i=ν j
  apply Measure.ext_of_Iic
  intro t
  have eq : (ν i).real (Ioi t)=(ν j).real (Ioi t):=by
    rw [read _ _ measurableSet_Ioi,read _ _ measurableSet_Ioi];exact high t i j
  have a:=measureReal_add_measureReal_compl (μ:=ν i) (s:=Iic t) measurableSet_Iic
  have b':=measureReal_add_measureReal_compl (μ:=ν j) (s:=Iic t) measurableSet_Iic
  rw [compl_Iic,full] at a b'
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (ν i).real (Iic t)=(ν j).real (Iic t)
  linarith only [a,b',eq]
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.PatternTriangle.balanced_pushforward
