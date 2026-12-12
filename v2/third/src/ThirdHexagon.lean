import ThirdSignatures

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} {E : I → I → Prop} {t : Fin 6 → I} {φ : I → Fin 9}

def clean (k : Fin 3) (s : Bool) := if s then origin k else far k

theorem isolation : ∀ k e s, core k ≠ endpointLabel k e s ∧
    ∀ j,Disjoint (patterns (core k)) (patterns j) →
      Disjoint (patterns (endpointLabel k e s)) (patterns j) → j=endpointLabel k e (!s) :=
  by decide +kernel

theorem between : ∀ k s, clean k s ∉ patterns (side k s) ∧
    representative (clean k s) ≠ side k s ∧
    ∀ j,Disjoint (patterns (side k s)) (patterns j) →
      Disjoint (patterns (representative (clean k s))) (patterns j) → j=core k :=
  by decide +kernel

theorem touch (sy : Symmetric E) (maxi : MaximalTF E) (m : Classes E t φ)
    (k : Fin 3) (s : Bool) (x : I) (hx : φ x=side k s) :
    ∃ z, φ z=core k ∧ E z x := by
  obtain ⟨avoid,different,only⟩:=between k s
  have ne : t (clean k s) ≠ x := fun hit => different
    ((m.rooted _).symm.trans ((congrArg φ hit).trans hx))
  have no : ¬ E (t (clean k s)) x := fun edge => avoid (hx ▸ (m.trace _ _).mpr edge)
  obtain ⟨y,a,xy⟩:=maxi _ _ ne no
  exact ⟨y,only _ (hx ▸ m.edge _ _ xy) ((m.rooted _) ▸ m.edge _ _ a),sy xy⟩

theorem variable_core (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (maxi : MaximalTF E) (m : Classes E t φ) (k : Fin 3) (active : RealEdge E φ k)
    (vary : Moves E φ (core k) (endpointLabel k true)) : ContainsChvatal E := by
  have change : ∀ e,Moves E φ (core k) (endpointLabel k e) := by
    intro e
    cases e
    · obtain ⟨x,y,a⟩:=active
      exact activity_moves sy tf (touch sy maxi m k) ⟨x.val,y.val,x.property,y.property,a⟩
    · exact vary
  have only : ∀ e s z x y,φ z=core k → φ x=endpointLabel k e s → E z y → E x y →
      φ y=endpointLabel k e (!s) := by
    intro e s z x y hz hx a b
    exact (isolation k e s).2 _ (hz ▸ m.edge _ _ a) (hx ▸ m.edge _ _ b)
  obtain ⟨q,h,b₀,b₁,loc,edge,hubs,bits⟩:=
    signatures sy tf maxi (fun e s => (isolation k e s).1) only change
  let v : SecondOccurrence.Site→I :=
    Sum.elim (fun r=>t (pillar k r)) (Sum.elim (fun p=>q p.1 p.2) h)
  have tag (j : SecondOccurrence.Site) : φ (v j)=siteClass k j := by
    rcases j with r|⟨e,s⟩|z
    · exact m.rooted _
    · exact loc _ _
    · exact hubs _
  have roots r j : SecondOccurrence.rootIndex r∈SecondOccurrence.pattern
      (SecondOccurrence.siteLabel j) ↔ E (v (.inl r)) (v j) := by
    rw [read_row,←tag]
    exact m.trace _ _
  have apart e f s u (diff : e≠f) : ¬ E (q e s) (q f u) := by
    intro hit
    have dis:=m.edge _ _ hit
    rw [loc,loc] at dis
    exact incompatible_ends _ _ _ _ _ diff dis
  have hub i j : ¬ E (h i) (h j) := by
    intro hit
    have dis:=m.edge _ _ hit
    rw [hubs,hubs] at dis
    exact distinct_patterns _ dis
  exact SecondOccurrence.fill_chart sy ir v b₀ b₁ roots edge apart hub bits

/-- On every active opposite pair the hub has a fixed row on the rest
of the core, unless the Chvátal witness already occurs. -/
theorem hub_uniformity (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (maxi : MaximalTF E) (m : Classes E t φ) (absent : ¬ ContainsChvatal E)
    (k : Fin 3) (active : RealEdge E φ k) {z z' x : I} (hz : φ z=core k) (hz' : φ z'=core k)
    (whereX : φ x=core (k+1) ∨ φ x=core (k+2)) : E z x ↔ E z' x := by
  obtain ⟨s,hx⟩ : ∃ s, φ x=endpointLabel k true s :=
    whereX.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have fixed := mt (variable_core sy ir tf maxi m k active) absent
  constructor
  · intro yes
    by_contra no
    exact fixed ⟨z,z',x,s,hz,hz',hx,yes,no⟩
  · intro yes
    by_contra no
    exact fixed ⟨z',z,x,s,hz',hz,hx,yes,no⟩
end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.isolation
#print axioms SparseHalfSuite.Graphon.Third.Six.between
#print axioms SparseHalfSuite.Graphon.Third.Six.touch
#print axioms SparseHalfSuite.Graphon.Third.Six.variable_core
#print axioms SparseHalfSuite.Graphon.Third.Six.hub_uniformity
