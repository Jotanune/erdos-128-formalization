import Rigidity_KernelCutRestriction
import Rigidity_KernelMatchingProfile

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Countable J] [DecidableEq J]

/-- At least the excess of the retained mass over four fifths lies on smaller
sides. All larger sides together with the unpaired remainder form a stable set. -/
theorem smaller_reserve (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hw : ∀ p,W p ∈ Icc 0 1) (c : X → ShoreLabel J) (hc : ∀ i, MeasurableSet (block c i))
    (r : ℝ) (u v : J → ℝ) (masses : partMass μ c=sideValues (2/5) r u v)
    (dom : W ≤ᵐ[μ.prod μ] fun p => matchingBill (c p.1) (c p.2))
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) :
    Summable u ∧ μ.real univ-4/5 ≤ ∑' i,u i := by
  have series := summable_part_mass μ c hc
  rw [masses] at series
  have us : Summable u := series.comp_injective (show Function.Injective (@smallLabel J) from fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
  have vs : Summable v := series.comp_injective (show Function.Injective (@largeLabel J) from fun _ _ h => Sum.inr.inj h)
  have old := block_series μ c hc (integrable_const (μ := μ) (1:ℝ))
  have o : occupation μ c (fun _ => (1:ℝ))=partMass μ c := by ext i;simp [occupation,partMass,setIntegral_const]
  rw [o,masses] at old
  have total := (shore_sum (2/5) r us vs).unique old
  simp at total
  have ind := large_independent μ c hc (fun p => (hw p).1) dom
  have size := alpha _ ind
  rw [large_mass μ c hc masses vs ind.1] at size
  exact ⟨us,by linarith⟩

omit [Countable J] [DecidableEq J] in theorem balance_quota {u : J → ℝ} (su : Summable u) (pos : ∀ i,0≤u i)
    {t : ℝ} (t0 : 0<t) (fits : t ≤ ∑' i,u i) :
    ∃ z : J → ℝ, (∀ i,z i ∈ Icc 0 (u i)) ∧ HasSum z (t/2) := by
  let m := ∑' i,u i
  let fraction := (t/2)/m
  have mp : 0<m := t0.trans_le fits
  have l0 : 0≤fraction := div_nonneg (by linarith) mp.le
  have l1 : fraction≤1 := (div_le_one mp).mpr (by dsimp only [m];linarith)
  have exactQ : fraction*m=t/2 := div_mul_cancel₀ _ mp.ne'
  exact ⟨fun i => fraction*u i,fun i => ⟨mul_nonneg l0 (pos i),mul_le_of_le_one_left (pos i) l1⟩,
    exactQ ▸ su.hasSum.mul_left fraction⟩

theorem restrict_submass (μ : Measure X) [IsFiniteMeasure μ] (select : exactSubmass μ) {H : Set X} (mh : MeasurableSet H) :
    exactSubmass (μ.restrict H) := by
  intro S t h
  let F : MeasSet X := ⟨S.val ∩ H,S.property.inter mh⟩
  have ms : (μ.restrict H).real S.val=μ.real F.val := measureReal_restrict_apply S.property
  obtain ⟨E,sub,size⟩ := select F t ⟨h.1,h.2.trans_eq ms⟩
  have incl : E.val ⊆ H := sub.trans inter_subset_right
  exact ⟨E,sub.trans inter_subset_left,by rw [measureReal_restrict_apply E.property,inter_eq_left.mpr incl,size]⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.smaller_reserve
#print axioms SparseHalfSuite.Graphon.balance_quota
#print axioms SparseHalfSuite.Graphon.restrict_submass

