import Rigidity_OutsideMass
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [LinearOrder J]

theorem three_disjoint_colours (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (A : Fin 3→Set X) (stable : ∀ i,stableSet μ W (A i)) (mass : ∀ i,μ.real (A i)=1/3)
    (apart : ∀ i j,i≠j → Disjoint (A i) (A j)) : ∃ c : X→Fin 3,∀ j,stableSet μ W (block c j) := by
  classical
  have cap (x : X) : multiplicity A x≤1 := by
    have d01 : x∈A 0 → x∈A 1 → False:=fun h k=>Set.disjoint_left.mp (apart 0 1 (by decide)) h k
    have d02 : x∈A 0 → x∈A 2 → False:=fun h k=>Set.disjoint_left.mp (apart 0 2 (by decide)) h k
    have d12 : x∈A 1 → x∈A 2 → False:=fun h k=>Set.disjoint_left.mp (apart 1 2 (by decide)) h k
    unfold multiplicity;rw [Fin.sum_univ_three]
    by_cases h0 : x∈A 0 <;> by_cases h1 : x∈A 1 <;> by_cases h2 : x∈A 2 <;>
      first | contradiction | exact False.elim (d01 h0 h1) | exact False.elim (d02 h0 h2) |
        exact False.elim (d12 h1 h2) | norm_num [Set.indicator,h0,h1,h2]
  have int : Integrable (multiplicity A) μ:=integrable_finset_sum _ (fun j _=>(integrable_const (1:ℝ)).indicator (stable j).1)
  have pay:=multiplicity_test μ A (fun i=>(stable i).1) univ MeasurableSet.univ
  simp only [setIntegral_univ,measureReal_restrict_apply_univ,Fin.sum_univ_three,mass] at pay
  have eq : (∫ x,multiplicity A x ∂μ)=∫ _,(1:ℝ) ∂μ := by simp;linarith only [pay]
  exact single_cover_colours μ A stable ((integral_eq_iff_of_ae_le int (integrable_const _) (Eventually.of_forall cap)).mp eq)

namespace PatternTriangle
variable {m : ℕ}

theorem three_exterior_colours (C : PatternTriangle J m) (μ : Measure X) [IsProbabilityMeasure μ]
    {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (regular : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) (weights : ∀ j,μ.real (B j)=1/3)
    (two : 2≤m) (size : Fintype.card J=3*m) (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ))
    (positive : ∀ i,0<μ.real (C.part B i)) (zero : (∑ i,C.slack μ W B i)=0) :
    ∃ c : X→Fin 3,∀ j,stableSet μ W (block c j) := by
  let F:=C.part B
  let E:=C.outer B
  let A (i : Fin 3):=E i∪F (i+1)
  have reg:=regular.mono (fun _ h=>h.trans alpha.symm)
  have ext:=C.balanced_exterior μ wm wb sy triangle reg B stable weights alpha two size cover positive zero
  have pay i:=C.outer_budget μ wm wb sy triangle reg B stable size (by omega) cover i (positive i) (ext i).2.2
  have inside i:=C.part_stable μ B stable (by omega) i
  have st (i : Fin 3) : stableSet μ W (A i) := by
    have cross:=C.outer_cross μ B stable size cover ((by decide : ∀ j : Fin 3,j≠j+1) i)
    exact independent_union μ (fun p=>(wb p).1) (pay i).1.1 (inside (i+1)).1
      ((pay i).1.2.mono fun _ eq l r=>(eq l r).le.not_gt) cross (noEdges_swap μ sy cross)
      ((inside (i+1)).2.mono fun _ eq l r=>(eq l r).le.not_gt)
  have mass (i : Fin 3) : μ.real (A i)=1/3 := by
    unfold A
    rw [measureReal_union (C.outer_away B i (i+1)) (inside (i+1)).1,(pay i).2,alpha,(ext i).2.1,(ext i).1]
    ring
  apply three_disjoint_colours μ A st mass
  intro i j ij
  have shift : i+1≠j+1 := (by decide : ∀ i j : Fin 3,i≠j → i+1≠j+1) i j ij
  refine Set.disjoint_left.mpr ?_
  rintro x (a|a) (b|b)
  · exact Set.disjoint_left.mp (C.outer_separate B size ij) a b
  · exact Set.disjoint_left.mp (C.outer_away B _ _) a b
  · exact Set.disjoint_left.mp (C.outer_away B _ _) b a
  · exact Set.disjoint_left.mp (C.parts_disjoint B (by omega) shift) a b
end PatternTriangle
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_disjoint_colours
#print axioms SparseHalfSuite.Graphon.PatternTriangle.three_exterior_colours
