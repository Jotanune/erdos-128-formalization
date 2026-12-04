import Rigidity_ColourCodegree
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Three sets in different colours whose members see the other two roots.
Each pair of sets is contained in the independent row of their shared root. -/
theorem three_root_independent (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (c : X→Fin 3) (col : ∀ i,stableSet μ W (block c i)) (S : Fin 3→Set X)
    (sm : ∀ i,MeasurableSet (S i)) (sub : ∀ i,S i⊆block c i) (root : Fin 3→X)
    (row : ∀ i,stableSet μ W (neighbours W (root i)))
    (adj : ∀ i j,i≠j → S i⊆neighbours W (root j)) :
    μ.real (S 0)+μ.real (S 1)+μ.real (S 2)≤kernelAlpha μ W := by
  let U := S 0 ∪ S 1 ∪ S 2
  have stable : stableSet μ W U := by
    refine ⟨((sm 0).union (sm 1)).union (sm 2),?_⟩
    filter_upwards [ae_all_iff.mpr (fun i=>(col i).2),ae_all_iff.mpr (fun i=>(row i).2)] with p own outside
    have pair (i j : Fin 3) (hi : p.1∈S i) (hj : p.2∈S j) : W p=0 := by
      by_cases eq : i=j
      · subst j;exact own i (sub i hi) (sub i hj)
      · have someRoot : ∀ i j : Fin 3,∃ k,i≠k ∧ j≠k := by decide
        obtain ⟨k,ik,jk⟩ := someRoot i j
        exact outside k (adj i k ik hi) (adj j k jk hj)
    rintro ((a|a)|a) ((b|b)|b) <;> exact pair _ _ a b
  have apart (i j : Fin 3) (ne : i≠j) : Disjoint (S i) (S j) := by
    refine disjoint_left.mpr fun x l r=>?_
    exact ne ((show c x=i from sub i l).symm.trans (sub j r))
  have cap := independent_le_alpha μ stable
  change μ.real (S 0 ∪ S 1 ∪ S 2)≤_ at cap
  rw [measureReal_union (disjoint_union_left.mpr ⟨apart 0 2 (by decide),apart 1 2 (by decide)⟩) (sm 2),
    measureReal_union (apart 0 1 (by decide)) (sm 1)] at cap
  exact cap

/-- Typical points may be chosen inside any positive measurable part. -/
theorem typical_in_part (μ : Measure X) [IsFiniteMeasure μ] {S : Set X} (pos : 0<μ.real S) {P : X→Prop} (good : ∀ᵐ x ∂μ,P x) : ∃ x,x∈S ∧ P x := by
  by_contra! h
  have off : ∀ᵐ x ∂μ,x∉S := good.mono fun x p inside=>h x inside p
  have z : μ S=0 := by simpa [ae_iff] using off
  exact pos.ne' (by simp [Measure.real,z])

/-- A nonedge with fully overlapping traces leaves precisely half the third
part outside both rows. -/
theorem uncovered_pair_mass (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W)
    (C : Set X) (x y : X) (m : ℝ) (size : μ.real C=2*m)
    (bx : ∀ᵐ z ∂μ,W (x,z)=0 ∨ W (x,z)=1) (by' : ∀ᵐ z ∂μ,W (y,z)=0 ∨ W (y,z)=1)
    (dx : degree (μ.restrict C) W x=m) (dy : degree (μ.restrict C) W y=m)
    (both : commonDegree (μ.restrict C) W (x,y)=m) :
    μ.real (C \ (neighbours W x ∪ neighbours W y))=m := by
  let ν := μ.restrict C
  let U := neighbours W x ∪ neighbours W y
  have mr z : MeasurableSet (neighbours W z) := measurable_prodMk_left (measurable_edges wm)
  have xmass : ν.real (neighbours W x)=m := (binary_row_measure ν wm (ae_restrict_of_ae bx)).symm.trans dx
  have ymass : ν.real (neighbours W y)=m := (binary_row_measure ν wm (ae_restrict_of_ae by')).symm.trans dy
  have co : ν.real (neighbours W x ∩ neighbours W y)=m :=
    (binary_common_measure ν wm (ae_restrict_of_ae bx) (ae_restrict_of_ae by')).symm.trans both
  have union := measureReal_union_add_inter (μ:=ν) (s:=neighbours W x) (mr y)
  have total := measureReal_add_measureReal_compl (μ:=ν) ((mr x).union (mr y))
  change ν.real U+ν.real Uᶜ=ν.real univ at total
  have covered : ν.real U=m := by linarith only [union,xmass,ymass,co]
  rw [covered,measureReal_restrict_apply_univ,size] at total
  have ident : ν.real Uᶜ=μ.real (C \ U) := by rw [measureReal_restrict_apply ((mr x).union (mr y)).compl,inter_comm];rfl
  change μ.real (C \ U)=m;linarith only [total,ident]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.three_root_independent
#print axioms SparseHalfSuite.Graphon.typical_in_part
#print axioms SparseHalfSuite.Graphon.uncovered_pair_mass
