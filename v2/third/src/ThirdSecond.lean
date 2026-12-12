import ThirdSignatures

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Second
open Minimum PathStructure DegreeReduction SecondOccurrence
noncomputable section
variable {I : Type} {E : I → I → Prop} {t : Fin 12 → I} {φ : I → Fin 25}

def tupleIndex (b : Bool) (k : Fin 8) := if b then leftIndex k else rightIndex k
def colourIndex (b : Bool) (k : Fin 8) := if b then right k else left k
def clean (e s : Bool) : Fin 12 := if e then (if s then 4 else 6) else (if s then 3 else 7)

theorem excluded_table : ∀ b k,
    tupleIndex b k ∉ pattern (colourIndex b k) ∧ canonical (tupleIndex b k) ≠ colourIndex b k ∧
    ∀ j,Disjoint (pattern (colourIndex b k)) (pattern j) →
      Disjoint (pattern (canonical (tupleIndex b k))) (pattern j) → j=colourIndex (!b) k :=
  by decide +kernel

theorem middle_table : ∀ e s,
    (20:Fin 25) ≠ endLabel e s ∧ clean e s ∉ pattern (endLabel e s) ∧
    canonical (clean e s) ≠ endLabel e s ∧
    (∀ j∈remaining,Disjoint (pattern (endLabel e s)) (pattern j) →
      Disjoint (pattern (canonical (clean e s))) (pattern j) → j=20) ∧
    ∀ j, Disjoint (pattern 20) (pattern j) → Disjoint (pattern (endLabel e s)) (pattern j) →
      j=endLabel e (!s) := by decide +kernel

theorem remainder (sy : Symmetric E) (maxi : MaximalTF E) (m : PatternMap E t φ)
    (none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y) (x : I) :
    φ x ∈ remaining := by
  have off (b : Bool) (k : Fin 8) : φ x ≠ colourIndex b k := by
    intro hx
    obtain ⟨avoid,different,only⟩:=excluded_table b k
    have ne : t (tupleIndex b k) ≠ x := fun hit => different
      ((m.rooted _).symm.trans ((congrArg φ hit).trans hx))
    have no : ¬ E (t (tupleIndex b k)) x := fun edge => avoid (hx ▸ (m.trace _ _).mpr edge)
    obtain ⟨y,a,xy⟩:=maxi _ _ ne no
    have hy := only (φ y) (hx ▸ m.edge _ _ xy) ((m.rooted _) ▸ m.edge _ _ a)
    cases b
    · exact none k x y hx hy xy
    · exact none k y x hy hx (sy xy)
  exact absent_labels _ fun i => ⟨off false i,off true i⟩

theorem central_touches (sy : Symmetric E) (maxi : MaximalTF E) (m : PatternMap E t φ)
    (rest : ∀ x,φ x∈remaining) (e s : Bool) (x : I) (hx : φ x=endLabel e s) :
    ∃ z, φ z=20 ∧ E z x := by
  obtain ⟨_,avoid,different,only,_⟩:=middle_table e s
  have ne : t (clean e s) ≠ x := fun hit => different
    ((m.rooted _).symm.trans ((congrArg φ hit).trans hx))
  have no : ¬ E (t (clean e s)) x := fun edge => avoid (hx ▸ (m.trace _ _).mpr edge)
  obtain ⟨y,a,xy⟩:=maxi _ _ ne no
  exact ⟨y,only _ (rest y) (hx ▸ m.edge _ _ xy) ((m.rooted _) ▸ m.edge _ _ a),sy xy⟩

theorem central_dichotomy (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (maxi : MaximalTF E) (m : PatternMap E t φ) (rest : ∀ x,φ x∈remaining) :
    ThreeColours E ∨ ContainsChvatal E := by
  by_cases both : ∀ e, ∃ x y, φ x=endLabel e false ∧ φ y=endLabel e true ∧ E x y
  · have vary := fun e => activity_moves sy tf (central_touches sy maxi m rest e) (both e)
    have only : ∀ e s z x y,φ z=20 → φ x=endLabel e s → E z y → E x y → φ y=endLabel e (!s) := by
      intro e s z x y hz hx a b
      exact (middle_table e s).2.2.2.2 _ (hz ▸ m.edge _ _ a) (hx ▸ m.edge _ _ b)
    obtain ⟨q,h,b₀,b₁,loc,edges,hubs,bits⟩:=
      signatures sy tf maxi (fun e s => (middle_table e s).1) only vary
    right
    refine ⟨fun i=>represented t q h (chart b₀ b₁ i),?_⟩
    exact fun i j=>((exact_charts b₀ b₁) i j).trans (chart_in_graph sy ir m loc edges hubs bits _ _)
  push_neg at both
  obtain ⟨e,off⟩:=both
  have table (c : Fin 25 → Fin 3)
      (tab : ∀ i∈remaining,∀ j∈remaining,c i=c j → Disjoint (pattern i) (pattern j) →
        missingPair (endLabel e false) (endLabel e true) i j) : ThreeColours E := by
    refine ⟨c ∘ φ,?_⟩
    intro x y he edge
    rcases tab _ (rest x) _ (rest y) he (m.edge x y edge) with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact off x y hx hy edge
    · exact off y x hy hx (sy edge)
  left
  cases e
  · exact table colB colour_b
  · exact table colA colour_a

/-- Only maximality, triangle-freeness and the actual incidence
of a saturated list enter. In particular no regularity or independent-set
upper bound is assumed. The ambient graph need not be finite. -/
theorem witness_dichotomy [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (maxi : MaximalTF E)
    (lab : ∀ i j,j∈near i ↔ E (t i) (t j))
    (four : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4) :
    ThreeColours E ∨ ContainsChvatal E := by
  obtain ⟨φ,m⟩:=make_map sy tf maxi t lab four
  by_cases none : ∀ i x y,φ x=left i → φ y=right i → ¬E x y
  · exact central_dichotomy sy ir tf maxi m (remainder sy maxi m none)
  · push_neg at none
    obtain ⟨i,x,y,hx,hy,e⟩:=none
    obtain ⟨z,hz⟩:=hub_occurs m maxi lab
    exact Or.inr (exclusive_witness sy ir m lab i hx hy hz e)
end
end SparseHalfSuite.Graphon.Third.Second
#print axioms SparseHalfSuite.Graphon.Third.Second.excluded_table
#print axioms SparseHalfSuite.Graphon.Third.Second.middle_table
#print axioms SparseHalfSuite.Graphon.Third.Second.remainder
#print axioms SparseHalfSuite.Graphon.Third.Second.central_touches
#print axioms SparseHalfSuite.Graphon.Third.Second.central_dichotomy
#print axioms SparseHalfSuite.Graphon.Third.Second.witness_dichotomy
