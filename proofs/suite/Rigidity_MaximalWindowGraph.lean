import Rigidity_ThirdCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def markedEdge (i j a b : I) := (a=i ∧ b=j) ∨ (a=j ∧ b=i)

omit [Fintype I] [DecidableEq I] in
theorem insert_noncommon (E : I→I→Prop) (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {i j : I} (ij : i≠j) (no : ¬∃ k,E i k ∧ E j k) :
    let R a b:=E a b ∨ markedEdge i j a b
    Symmetric R ∧ Irreflexive R ∧ TriangleFree R := by
  intro R
  have rr : Irreflexive R := by
    intro k h;rcases h with e|⟨a,b⟩|⟨a,b⟩
    · exact ir _ e
    · exact ij (a.symm.trans b)
    · exact ij (b.symm.trans a)
  have ss : Symmetric R := by
    intro a b h;rcases h with e|⟨p,q⟩|⟨p,q⟩
    · exact Or.inl (sy e)
    · exact Or.inr (Or.inr ⟨q,p⟩)
    · exact Or.inr (Or.inl ⟨q,p⟩)
  have clash (k : I) (a : R i k) (b : R j k) : False := by
    have ni : k≠i:=fun eq=>rr i (eq ▸ a)
    have nj : k≠j:=fun eq=>rr j (eq ▸ b)
    have old {r : I} (h : R r k) : E r k:=by
      rcases h with e|⟨_,eq⟩|⟨_,eq⟩
      · exact e
      · exact False.elim (nj eq)
      · exact False.elim (ni eq)
    exact no ⟨k,old a,old b⟩
  have marked {a b k : I} (h : markedEdge i j a b) (p : R b k) (q : R k a) : False := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact clash k (ss q) p
    · exact clash k p (ss q)
  refine ⟨ss,rr,?_⟩
  intro a b c ab bc ca
  rcases ab with e|m
  · rcases bc with f|m
    · rcases ca with h|m
      · exact tf a b c e f h
      · exact marked m (Or.inl e) (Or.inl f)
    · exact marked m ca (Or.inl e)
  · exact marked m bc ca

theorem maximal_extension_common (g : WindowGraph) :
    ∃ s : Finset (g.Sites×g.Sites),validExtension g.rel s ∧
      ∀ i j,i≠j → ¬edgeRelation s i j → ∃ k,edgeRelation s i k ∧ edgeRelation s j k := by
  classical
  obtain ⟨s,ok,maximal⟩:=maximal_extension_edges g.rel g.sym g.loopless g.tri
  let E:=edgeRelation s
  refine ⟨s,ok,?_⟩
  intro i j ij missing
  by_contra no
  have none : ¬∃ k,E i k ∧ E j k:=no
  obtain ⟨ss,rr,tf⟩:=insert_noncommon E ok.2.1 ok.2.2.1 ok.2.2.2 ij none
  let t:=univ.filter (fun z : g.Sites×g.Sites=>E z.1 z.2 ∨ markedEdge i j z.1 z.2)
  have eq : edgeRelation t=fun a b=>E a b ∨ markedEdge i j a b:=by funext a b;simp [edgeRelation,t]
  have vt : validExtension g.rel t:=by
    unfold validExtension;rw [eq];exact ⟨fun a b h=>Or.inl (ok.1 a b h),ss,rr,tf⟩
  have sub : s⊆t:=by intro p hp;exact mem_filter.mpr ⟨mem_univ _,Or.inl hp⟩
  have added : edgeRelation t i j:=eq ▸ Or.inr (Or.inl ⟨rfl,rfl⟩)
  rw [maximal t vt sub] at added
  exact missing added
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.insert_noncommon
#print axioms SparseHalfSuite.Graphon.maximal_extension_common
