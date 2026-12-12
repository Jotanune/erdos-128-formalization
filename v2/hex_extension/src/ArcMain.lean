import ArcTotals
import ArcEnergy
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

theorem consecutive_half {I : Type} [Fintype I] [DecidableEq I]
    (s : Sequence I n k) {m:ℕ} (even : n=m+m) (low : ∀ i,(∑ j,adjacency s.label i j)<(Fintype.card I:ℝ)*(2/5)) :
    ∃ T : Finset I, 2*T.card=Fintype.card I ∧ energy (adjacency s.label) (shore (uniform I) T)<1/50:=by
  obtain ⟨a,payment⟩:=s.layout.cheap even (s.credit low)
  have size : Fintype.card I=n:=(Fintype.card_congr s.site).symm.trans (Fintype.card_fin _)
  have short : m≤n:=by omega
  refine ⟨s.segment a m,by rw [size,s.segment_size _ short];omega,?_⟩
  rw [shore_energy,size]
  have n0 : (0:ℝ)<n:=by exact_mod_cast s.size
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [s.segment_price a short,payment]

/-- The nonempty even ordinary case. The large-independent-set part
uses the finite completion theorem proved in the base library. -/
theorem ordinary : Crown.OrdinaryAndrasfai:=by
  intro k hk I _ _ _ φ even
  let n:=Fintype.card I
  obtain ⟨e,mono⟩:=sorted φ (n:=n) rfl
  let s:Sequence I n k:=⟨Fintype.card_pos,hk,e,φ,mono⟩
  change ∃ h:Finset I,2*h.card=Fintype.card I ∧ energy (adjacency φ) (shore (uniform I) h)≤1/50
  rcases le_or_gt (beta (adjacency φ) (uniform I)) (1/50) with good|bad
  · obtain ⟨T,sz,pay⟩:=Completion.even_ordinary_optimum (symmetric φ) (diagonal φ)
      (nonnegative φ) even
    exact ⟨T,sz,pay.trans_le good⟩
  · obtain ⟨m,hm⟩:=even
    obtain ⟨T,sz,pay⟩:=consecutive_half s hm (strict_degree φ bad)
    exact ⟨T,sz,pay.le⟩

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.consecutive_half
#print axioms SparseHalfSuite.Graphon.Third.Arc.ordinary
