import Inertia_PetersenDelete
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open TraceCut Minimum PathStructure DegreeReduction FiniteRows PentagonGluing FiniteCheck
noncomputable section

/-- The induction is on the number of pieces. Deletion pays an actual root
hand against the chosen residual profile; the heavy case uses the colouring
forced by the shortest odd cycle. Zero piece weights are allowed. -/
theorem completed_quotient_half (table : CubicPanelCensus) {I : Type} [Fintype I] [DecidableEq I]
    {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {A : M (I×Fin 10)} (model : Completed A E) {p : V I} (hp : capacities p) :
    goodHands A p := by
  classical
  by_cases small : ∃ r,value p (traceRow E univ r)≤(8/15)*(1-p r)
  · obtain ⟨r,light⟩:=small
    apply delete_half r ir model hp light
    intro q law
    exact completed_quotient_half table (E:=fun (i j : {k : I // k≠r})=>E i.val j.val)
      (fun _ _ h=>sy h) (fun i=>ir i.val) (fun i j k=>tf i.val j.val k.val)
      (model.pull Subtype.val Subtype.val_injective) law
  · obtain ⟨c,proper⟩ := (removal_or_coloring sy ir tf hp).resolve_left small
    push_neg at small
    exact colour_half table model hp c proper small
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:=r) (by simp)

theorem petersen_degree : ∀ s,(∑ t,panelBits Petersen.adjacent s t)=3 := by decide

theorem completed_regular {I : Type} [Fintype I] {E : I→I→Prop} {A : M (I×Fin 10)}
    (model : Completed A E) : ∃ d : M I,∀ i j s,(∑ t,A (i,s) (j,t))=d i j := by
  classical
  let d i j : ℝ := if i=j ∨ E i j then 3 else 0
  refine ⟨d,fun i j s=>?_⟩
  by_cases eq : i=j
  · subst j;simp only [d,true_or,if_true];simp_rw [model.diagonal]
    have entry t : realMatrix Petersen.adjacent s t=(panelBits Petersen.adjacent s t:ℝ) := by
      cases h : Petersen.adjacent s t <;> simp [realMatrix,panelBits,h]
    simp_rw [entry];exact_mod_cast petersen_degree s
  · by_cases edge : E i j
    · obtain ⟨C,c,coeff⟩ := model.present _ _ edge
      simp only [d,edge,or_true,if_true];simp_rw [coeff]
      change (∑ t,(panelBits C s t:ℝ))=3;exact_mod_cast c.1 s
    · simp [d,eq,edge,model.absent i j eq edge]

theorem completed_centered (table : CubicPanelCensus) {I : Type} [Fintype I] [DecidableEq I]
    {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {A : M (I×Fin 10)} (model : Completed A E) {p : V I} (hp : capacities p) :
    ∃ g : I→V (Fin 10),(∀ i,Five (g i)) ∧ capacities (fun _ : Bool=>(1/2:ℝ)) ∧
       Centered A (pieceWeight p) (fun _ : Bool=>1/2) (oriented p g) := by
  obtain ⟨g,five,paid⟩ := completed_quotient_half table sy ir tf model hp
  obtain ⟨d,degree⟩ := completed_regular model
  exact ⟨g,five,centered_piece_witness A model.symmetric hp d degree g five paid⟩
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.completed_quotient_half
#print axioms SparseHalfSuite.PetersenPieces.petersen_degree
#print axioms SparseHalfSuite.PetersenPieces.completed_regular
#print axioms SparseHalfSuite.PetersenPieces.completed_centered
