import Rigidity_SeparatedRows

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X T : Type*} [MeasurableSpace X]

theorem finite_row_law (μ : Measure X) [IsProbabilityMeasure μ] (r : X → T)
    (mr : ∀ t,MeasurableSet {x | r x=t}) {m : ℝ}
    (law : ∀ᵐ x ∂μ, 0<μ.real {y | r y=r x} ∧ μ.real {y | r y=r x}=m) :
    0<m ∧ (positiveRows μ r).Finite ∧
      (∀ a∈positiveRows μ r, μ.real {y | r y=a}=m) ∧
      ∀ᵐ x ∂μ,r x∈positiveRows μ r := by
  classical
  obtain ⟨_,p,e⟩ := law.exists
  have pos : 0<m := e ▸ p
  let P := positiveRows μ r
  let cell (t : T) := {y | r y=t}
  have eq (a : T) (ha : a∈P) : μ.real (cell a)=m := by
    by_contra ng
    have avoid : ∀ᵐ x ∂μ, x∉cell a := by
      filter_upwards [law] with x hx mem
      exact ng (by change r x=a at mem;simpa [cell,mem] using hx.2)
    have zero : μ (cell a)=0 := by simpa [ae_iff] using avoid
    exact (ne_of_gt ha) zero
  refine ⟨pos,?_,eq,law.mono fun x hx=>?_⟩
  · by_contra inf
    haveI : Infinite P := Set.infinite_coe_iff.mpr inf
    obtain ⟨n,large⟩ := exists_nat_gt (1/m)
    obtain ⟨S,card⟩ := Infinite.exists_subset_card_eq P n
    have dis : Set.PairwiseDisjoint (↑S : Set P) (fun u : P => cell u.val) := by
      intro a _ b _ ne
      exact disjoint_left.mpr fun _ l r'=>ne (Subtype.ext (l.symm.trans r'))
    have sum := measureReal_biUnion_finset (μ:=μ) (s:=S) dis (fun a _=>mr a.val)
    have up := measureReal_mono (μ:=μ) (subset_univ (⋃ a∈S,cell a.val))
    simp only [eq _ (Subtype.property _),Finset.sum_const, nsmul_eq_mul,card] at sum
    rw [sum] at up
    simp only [measureReal_univ_eq_one] at up
    exact (not_lt.mpr up) ((div_lt_iff₀ pos).mp large)
  · change 0<μ {y | r y=r x}
    exact lt_of_le_of_ne (zero_le _) (fun h=>by
      have z := (measureReal_eq_zero_iff (measure_ne_top μ {y | r y=r x})).2 h.symm
      exact (ne_of_gt hx.1) z)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_row_law
