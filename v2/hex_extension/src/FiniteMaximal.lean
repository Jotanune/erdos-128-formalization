import FiniteTargets
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Finite
open Minimum PathStructure DegreeReduction Hexagon Vega Crown
noncomputable section
set_option maxHeartbeats 1300000
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {n : ℕ}

def add (E : I→I→Prop) (x y i j : I) := E i j ∨ i=x ∧ j=y ∨ i=y ∧ j=x

omit [Fintype I] [DecidableRel E] in
theorem insert_edge (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {x y : I} (off : x≠y) (apart : ¬∃ z,E x z ∧ E y z) :
    Symmetric (add E x y) ∧ Irreflexive (add E x y) ∧ TriangleFree (add E x y) :=by
  let G:=add E x y
  have gs : Symmetric G:=by
    rintro a b (p|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl (sy p)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have gi : Irreflexive G:=by
    rintro a (p|⟨h,j⟩|⟨h,j⟩)
    · exact ir _ p
    · exact off (h.symm.trans j)
    · exact off (j.symm.trans h)
  have miss (z) (a : G x z) (b : G y z) : False:=by
    have old {u} (e : G u z) : E u z :=by
      rcases e with p|⟨_,rfl⟩|⟨_,rfl⟩
      · exact p
      · exact False.elim (gi _ b)
      · exact False.elim (gi _ a)
    exact apart ⟨z,old a,old b⟩
  have original {u v z} (e : G u v) (f : G v z) (g : G z u) : E u v :=by
    rcases e with p|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact False.elim (miss _ (gs g) f)
    · exact False.elim (miss _ f (gs g))
  exact ⟨gs,gi,fun i j k a b c=>tf i j k (original a b c) (original b c a) (original c a b)⟩

omit [DecidableRel E] in
theorem complete (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) :
    ∃ G : I→I→Prop,E≤G ∧ Symmetric G ∧ Irreflexive G ∧ TriangleFree G ∧ MaximalTF G:=by
  classical
  let A:= {G : I→I→Prop | E≤G ∧ Symmetric G ∧ Irreflexive G ∧ TriangleFree G}
  obtain ⟨G,⟨under,sym,irr,free⟩,maxi⟩:=(Set.toFinite A).exists_maximal ⟨E,le_rfl,sy,ir,tf⟩
  refine ⟨G,under,sym,irr,free,?_⟩
  intro x y off h
  by_contra miss
  have ext : G≤add G x y:=fun _ _=>Or.inl
  have top : add G x y ≤ G:=maxi ⟨under.trans ext,insert_edge sym irr free off miss⟩ ext
  exact h (top x y (Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem strict_occurrence (law : capacities w) (positive : ∀ i,0<w i)
    (low : ∀ i,1/3<row (matrixOf E) w i) : FourOccurrenceProperty E:=by
  intro m hm _ t
  by_contra! h
  have eq:=(saturated_list w law positive (fun i=>(low i).le) (Fintype.card_fin _) t h).2
  let j:Fin (3*m):=⟨0,by omega⟩
  exact (low (t j)).ne (eq j).symm

end
end SparseHalfSuite.Graphon.Third.Finite
#print axioms SparseHalfSuite.Graphon.Third.Finite.insert_edge
#print axioms SparseHalfSuite.Graphon.Third.Finite.complete
#print axioms SparseHalfSuite.Graphon.Third.Finite.strict_occurrence
