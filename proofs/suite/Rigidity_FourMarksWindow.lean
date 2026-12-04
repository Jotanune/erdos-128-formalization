import Rigidity_FiniteCoverBound
import Rigidity_FiniteMarkedLimit
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

def MarkRadius (b η : ℝ) (m : ℕ) := ∀ (g : WindowGraph) (w : V g.Sites),capacities w →
    (∀ i,1/3-η≤row (matrixOf g.rel) w i) →
    (∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3+η) →
    ∀ t : Fin (3*m)→g.Sites, (∀ i,(univ.filter (fun j=>g.rel (t j) i)).card≤m) → beta (matrixOf g.rel) w<b

theorem mark_radius (classification : RegulatedFourTargets) (catalogue : TwelveCensus) (compactness : KernelCutCompactness)
    (counting : StarBookCounting) {m : ℕ} (pos : 0<m) {b : ℝ} (strict : 23/1152<b) :
    ∃ η : ℝ,0<η ∧ MarkRadius b η m := by
  obtain ⟨η,ep,win⟩:=finite_marked_window (J:=Fin (3*m)) classification catalogue compactness counting pos (Fintype.card_fin _) strict
  refine ⟨η,ep,?_⟩
  intro g w hw low high t counts
  obtain ⟨P⟩:=finite_presentation g w hw
  obtain ⟨adm,degree,alpha,cost⟩:=finite_pattern_step P low high
  obtain ⟨D,stable,masses,overlap⟩:=finite_marked_neighbours P t (fun j=>low _) counts
  rw [←cost]
  exact win _ adm degree alpha D stable masses (Eventually.of_forall overlap)

theorem mark_radius_mono {b η ε : ℝ} {m : ℕ} (win : MarkRadius b η m) (small : ε≤η) : MarkRadius b ε m := by
  intro g w hw low high t cap
  exact win g w hw (fun i=>(by linarith : 1/3-η≤1/3-ε).trans (low i))
    (fun s ind=>(high s ind).trans (by linarith)) t cap

theorem finite_four_mark_window (classification : RegulatedFourTargets) (catalogue : TwelveCensus)
    (compactness : KernelCutCompactness) (counting : StarBookCounting) {b : ℝ} (strict : 23/1152<b) :
    ∃ η : ℝ,0<η ∧ ∀ (g : WindowGraph) (w : V g.Sites),capacities w →
      (∀ i,1/3-η≤row (matrixOf g.rel) w i) →
      (∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3+η) →
      ¬FourOccurrenceProperty g.rel → beta (matrixOf g.rel) w<b := by
  have work (m : ℕ) (hm : 0<m):=mark_radius classification catalogue compactness counting hm strict
  obtain ⟨a,ap,ha⟩:=work 1 (by decide)
  obtain ⟨c,cp,hc⟩:=work 2 (by decide)
  obtain ⟨d,dp,hd⟩:=work 3 (by decide)
  obtain ⟨e,ep,he⟩:=work 4 (by decide)
  let η:=min (min a c) (min d e)
  have radius (m : ℕ) (lo : 1≤m) (hi : m≤4) : MarkRadius b η m := by
    interval_cases m
    · exact mark_radius_mono ha ((min_le_left _ _).trans (min_le_left _ _))
    · exact mark_radius_mono hc ((min_le_left _ _).trans (min_le_right _ _))
    · exact mark_radius_mono hd ((min_le_right _ _).trans (min_le_left _ _))
    · exact mark_radius_mono he ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η,lt_min (lt_min ap cp) (lt_min dp ep),?_⟩
  intro g w hw low high no
  unfold FourOccurrenceProperty at no;push_neg at no
  obtain ⟨m,lo,hi,t,cap⟩:=no
  exact radius m lo hi g w hw low high t cap
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.mark_radius
#print axioms SparseHalfSuite.Graphon.mark_radius_mono
#print axioms SparseHalfSuite.Graphon.finite_four_mark_window
