import Rigidity_FourMarksWindow
import Rigidity_MaximalWindowGraph
import Rigidity_VegaPullback
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section

def FiniteThirdRadius (η b : ℝ) : Prop:=∀ (g : WindowGraph) (w : V g.Sites),capacities w →
      (∀ i,1/3-η≤row (matrixOf g.rel) w i) →
      (∀ S : Finset g.Sites,Independent g.rel S → value w S≤1/3+η) → beta (matrixOf g.rel) w<b

theorem finite_third_window (classification : RegulatedFourTargets) (catalogue : TwelveCensus) (targets : TargetClassification)
    (compactness : KernelCutCompactness) (counting : StarBookCounting) {b : ℝ} (strict : 23/1152<b) :
    ∃ η : ℝ,0<η ∧ FiniteThirdRadius η b := by
  classical
  obtain ⟨a,ap,marks⟩:=finite_four_mark_window classification catalogue compactness counting strict
  obtain ⟨e,ep,colors⟩:=finite_three_colour_window compactness counting ((by norm_num : (1/54:ℝ)<23/1152).trans strict)
  let η:=min (min a e) (1/1000000)
  have ea : η≤a:=(min_le_left _ _).trans (min_le_left _ _)
  have ee : η≤e:=(min_le_left _ _).trans (min_le_right _ _)
  have tiny : η≤1/1000000:=min_le_right _ _
  have pos : 0<η:=lt_min (lt_min ap ep) (by norm_num)
  refine ⟨η,pos,?_⟩
  intro g w hw low high
  obtain ⟨s,valid,saturated⟩:=maximal_extension_common g
  let G : WindowGraph:=⟨g.predOrder,fun i j=>decide (edgeRelation s i j),by simpa using valid.2.1,
    by simpa using valid.2.2.1,by simpa using valid.2.2.2⟩
  have edge : G.rel=edgeRelation s:=by funext i j;simp [WindowGraph.rel,G]
  obtain ⟨degrees,support,prices⟩:=finite_extension_bounds g.rel s valid w hw
  have matrices : matrixOf G.rel=matrixOf (edgeRelation s):=by
    funext i j;unfold matrixOf;split <;> rename_i h
    · rw [if_pos (edge ▸ h)]
    · rw [if_neg (edge ▸ h)]
  rw [←matrices] at degrees prices
  rw [←edge] at support saturated
  apply lt_of_le_of_lt prices
  have lower (i : G.Sites) : 1/3-η≤row (matrixOf G.rel) w i:=(low i).trans (degrees i)
  have upper (S : Finset G.Sites) (ind : Independent G.rel S):value w S≤1/3+η:=high S (support S ind)
  by_cases property : FourOccurrenceProperty G.rel
  · rcases targets G saturated property with ⟨c,ind⟩|⟨K,fin,dec,⟨D⟩⟩
    · exact colors G w hw (fun i=>(by linarith : 1/3-e≤1/3-η).trans (lower i))
        (fun S h=>(upper S h).trans (by linarith)) c ind
    · letI : Fintype K:=fin
      letI : DecidableEq K:=dec
      have up (i : G.Sites) : row (matrixOf G.rel) w i≤1/3+η := by
        let N:=univ.filter (G.rel i)
        have ind : Independent G.rel N := by
          intro j hj k hk adj;exact G.tri i j k (mem_filter.mp hj).2 adj (G.sym (mem_filter.mp hk).2)
        have pay : row (matrixOf G.rel) w i=value w N := by
          change (∑ j,(if G.rel i j then (1:ℝ) else 0)*w j)=∑ j∈univ.filter (G.rel i),w j
          rw [Finset.sum_filter];apply sum_congr rfl;intro j _;by_cases h : G.rel i j <;> simp [h]
        exact pay.trans_le (upper N ind)
      exact (D.physical_bound w hw pos.le tiny lower up).trans_lt ((by norm_num : (14752701683/750498000000:ℝ)<23/1152).trans strict)
  · exact marks G w hw (fun i=>(by linarith : 1/3-a≤1/3-η).trans (lower i))
      (fun S h=>(upper S h).trans (by linarith)) property
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_third_window
