import Main_ColoredGramPorts
import Main_ColoredCanonicalAssignment
import Main_ColoredMeanLedger
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger PentagonGluing

def GramSlot.drawFlag (s:GramSlot) (a:ColourSix) (rev:Bool):Option (Fin s.width):=
  flagAt s.block s.width (s.stage.draw a rev)

theorem flag_some (b n:Nat) (u:Option (Nat×Nat)) (i:Fin n):
    flagAt b n u=some i ↔ u=some (b,i.val):=by
  cases u with
  | none=>simp [flagAt]
  | some p=>
    rcases p with ⟨d,k⟩
    by_cases h:d=b ∧ k<n
    · obtain ⟨rfl,lt⟩:=h
      simp [flagAt,lt,Fin.ext_iff]
    · simp [flagAt,h]
      intro h1 h2
      exact h ⟨h1,h2.symm▸i.isLt⟩

theorem GramSlot.flag_event (s:GramSlot) (i j:Fin s.width) (a:ColourSix) (rev:Bool):
    (s.indicator i j a rev:ℝ)=flagIndicator (s.drawFlag a rev) (s.drawFlag a (!rev)) i j:=by
  simp only [GramSlot.indicator,flagIndicator,GramSlot.drawFlag,flag_some]
  split <;> norm_num

theorem GramSlot.expectation_port {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:PathStructure.TriangleFree E) (S:Finset I) (w:V I) (hw:capacities w)
    (s:GramSlot) (used:s∈rawSlots) (i j:Fin s.width) (order:i≤j) (rev:Bool) (cols:Fin 1031→Column)
    (check:∀ k,gramAtlas.matches (archive.plain k) (cols k)=true):
    (average (typeMass (sample w 6) (archive.owner ∘ drawType E S w))
      (fun k=>(incidence (s.coord i j) (cols k):ℝ)))/(s.stage.divisor:ℝ)=
    average (sample w 6) (fun u=>flagIndicator (s.drawFlag (observation E S u) rev)
        (s.drawFlag (observation E S u) (!rev)) i j):=by
  have move:∀ {K:Type} [Fintype K] (π:V K) (f:K→ℝ) (d:ℝ),average π f/d=average π (fun k=>f k/d):=by
    intro K _ π f d;simp only [div_eq_mul_inv,mul_comm _ d⁻¹,avg_scale]
  rw [move]
  simp_rw [s.port_price used i j order rev _ _ (check _)]
  rw [(chosen_prices E sy ir tf S w hw).2.2.2.1]
  simp_rw [s.flag_event]

noncomputable def GramSlot.moment {I:Type} [Fintype I] [DecidableEq I] (s:GramSlot)
    (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:V I) (i j:Fin s.width):ℝ:=
  average (sample w 6) (fun u=>flagIndicator (s.drawFlag (observation E S u) false) (s.drawFlag (observation E S u) true) i j)

theorem GramSlot.event_swap (s:GramSlot) (a:ColourSix) (i j:Fin s.width):
    flagIndicator (s.drawFlag a true) (s.drawFlag a false) i j=flagIndicator (s.drawFlag a false) (s.drawFlag a true) j i:=by
  unfold flagIndicator
  by_cases ok:s.drawFlag a true=some i ∧ s.drawFlag a false=some j
  · simp [ok,ok.1,ok.2]
  · have no:¬(s.drawFlag a false=some j ∧ s.drawFlag a true=some i):=fun h=>ok ⟨h.2,h.1⟩
    simp [ok,no]

theorem GramSlot.moment_symmetric {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (sy:Symmetric E) (ir:Irreflexive E) (tf:PathStructure.TriangleFree E) (S:Finset I) (w:V I) (hw:capacities w)
    (s:GramSlot) (used:s∈rawSlots) (cols:Fin 1031→Column) (check:∀ k,gramAtlas.matches (archive.plain k) (cols k)=true):
    ∀ i j,s.moment E S w i j=s.moment E S w j i:=by
  have up (i j:Fin s.width) (le:i≤j):s.moment E S w i j=s.moment E S w j i:=by
    have equality:=(s.expectation_port E sy ir tf S w hw used i j le false cols check).symm.trans
      (s.expectation_port E sy ir tf S w hw used i j le true cols check)
    simpa only [Bool.not_true,Bool.not_false,s.event_swap,GramSlot.moment] using equality
  intro i j
  rcases le_total i j with ij|ji
  · exact up i j ij
  · exact (up j i ji).symm

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flag_some
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.flag_event
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.expectation_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.event_swap
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.GramSlot.moment_symmetric
