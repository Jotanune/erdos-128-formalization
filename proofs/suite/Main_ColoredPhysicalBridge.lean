import Main_ColoredPrimaryCollection
import Main_ColoredMarkedLedger
import Main_ColoredObservationCost
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ}

theorem excludes_checked
    (plainCheck:∀ cols,plainColumns=some cols → ∀ k:Fin 1031,∃ c,cols[k.val]?=some c ∧ primaryCheck c (archive.plain k)=true)
    (markCheck:∀ cols,markedColumns=some cols → ∀ k:Fin 5927,∃ c,cols[k.val]?=some c ∧ markedAtlas.matches c (archive.marked k)=true)
    (i:Fin 17):¬CutInstance i E S w x z L:=by
  intro h
  obtain ⟨plain,mark,base,fees,read0,read1,run0,run1,negative⟩:=
    observed_negative i E h.symmetry h.loopless h.triangleFree w h.probability S
  rw [(packet_geometry i).1] at read0
  rw [(packet_geometry i).2.1] at read1
  have up:=h.base_payment plain read0 (fun k=>by
    obtain ⟨col,read,good⟩:=plainCheck plain read0 k
    simpa only [read,Option.getD_some] using good) base run0
  have aux:=h.marked_payment mark (fun k=>by
    obtain ⟨col,read,good⟩:=markCheck mark read1 k
    simpa only [read,Option.getD_some] using good) fees run1
  exact (not_lt_of_ge (add_nonneg up aux)) negative
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.excludes_checked
