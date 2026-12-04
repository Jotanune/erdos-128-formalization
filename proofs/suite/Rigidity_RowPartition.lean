import Rigidity_FiniteRowLaw
import Rigidity_KernelEnergy

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X T : Type} [MeasurableSpace X]

theorem realize_row_partition (μ : Measure X) [IsProbabilityMeasure μ] (r : X → T)
    (mr : ∀ t,MeasurableSet {x | r x=t}) {m : ℝ}
    (law : ∀ᵐ x ∂μ, 0<μ.real {y | r y=r x} ∧ μ.real {y | r y=r x}=m) :
    let P := positiveRows μ r
    ∃ (idx : X→P), P.Finite ∧ (∀ i,MeasurableSet (block idx i)) ∧
      (∀ i,μ.real (block idx i)=m) ∧ (∀ᵐ x ∂μ,(idx x).val=r x) := by
  classical
  obtain ⟨_,fin,weights,ae⟩ := finite_row_law μ r mr law
  let P := positiveRows μ r
  have good : MeasurableSet {x | r x∈P} := by
    have eq : {x | r x∈P} = ⋃ i∈P,{x | r x=i} := by ext x;simp
    rw [eq];exact MeasurableSet.biUnion fin.countable (fun i _=>mr i)
  obtain ⟨x₀,h₀⟩ := ae.exists
  let d : P := ⟨r x₀,h₀⟩
  let idx (x : X) : P := if h : r x ∈ P then ⟨r x,h⟩ else d
  have agree : ∀ᵐ x ∂μ,(idx x).val=r x := ae.mono fun x h=>by change r x∈P at h;simp [idx,h]
  refine ⟨idx,fin,?_,?_,agree⟩
  · intro i
    by_cases id : d=i
    · have eq : block idx i={x | r x=i.val} ∪ {x | r x∈P}ᶜ := by
        ext x
        by_cases hit : r x∈P <;> simp [block,idx,hit,id,Subtype.ext_iff]
      rw [eq];exact (mr _).union good.compl
    · have eq : block idx i={x | r x=i.val} := by
        ext x;by_cases hit : r x∈P
        · simp [block,idx,hit,Subtype.ext_iff]
        · have ne : r x≠i.val := fun e=>hit (e ▸ i.property)
          simp [block,idx,hit,id,ne]
      rw [eq];exact mr _
  · intro i
    have eq : block idx i =ᵐ[μ] {x | r x=i.val} := by
      filter_upwards [agree] with x hx
      change (idx x=i) = (r x=i.val)
      exact propext (Subtype.ext_iff.trans (by rw [hx]))
    exact (congrArg ENNReal.toReal (measure_congr eq)).trans (weights i i.property)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.realize_row_partition
