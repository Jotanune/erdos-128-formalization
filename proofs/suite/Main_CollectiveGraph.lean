import Inertia_Minimum
namespace SparseHalfSuite.Cuts.Collective
open PathStructure
variable {V : Type} (E : V→V→Prop) (X J : Set V) (a : V)
def Star (i j : V) := (i=a ∧ j∈J) ∨ (j=a ∧ i∈J)
def Hit (z : V) := z∈X ∧ E a z ∧ ∃ b∈J,E z b
def Near (z : V) := z∉X ∧ E a z
def Delete (i j : V) :=
  (i=a ∧ Hit E X J a j) ∨ (j=a ∧ Hit E X J a i) ∨
  (i∈J ∧ Near E X a j ∧ E i j) ∨ (j∈J ∧ Near E X a i ∧ E j i)
def Graph (i j : V) := Star J a i j ∨ (E i j ∧ ¬Delete E X J a i j)

theorem graph_safe (sym : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (ax : a∈X) (disj : ∀ b∈J,b∉X) (ind : ∀ b∈J,∀ c∈J,¬E b c) :
    Symmetric (Graph E X J a) ∧ Irreflexive (Graph E X J a) ∧ TriangleFree (Graph E X J a) := by
  have aj : a∉J := fun h=>disj a h ax
  have sd {i j : V} (ed : Delete E X J a i j) : Delete E X J a j i := by
    rcases ed with h|h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have sy : Symmetric (Graph E X J a) := by
    intro i j ij;rcases ij with (h|h)|⟨old,hd⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨sym old, fun t=>hd (sd t)⟩
  have loop : Irreflexive (Graph E X J a) := by
    intro i ii;rcases ii with (⟨rfl,j⟩|⟨rfl,j⟩)|⟨old,_⟩
    · exact aj j
    · exact aj j
    · exact ir _ old
  have anchored {b c : V} (bj : b∈J) (bc : Graph E X J a b c) (ca : Graph E X J a c a) : False := by
    have ba : b≠a := fun eq=>aj (eq ▸ bj)
    have cna : c≠a := fun eq=>loop _ (eq ▸ ca)
    have bcOld : E b c ∧ ¬Delete E X J a b c := by
      rcases bc with (⟨eq,_⟩|⟨eq,_⟩)|old
      · exact (ba eq).elim
      · exact (cna eq).elim
      · exact old
    have cj : c∉J := fun j=>ind b bj c j bcOld.1
    have caOld : E c a ∧ ¬Delete E X J a c a := by
      rcases ca with (⟨eq,_⟩|⟨_,j⟩)|old
      · exact (cna eq).elim
      · exact (cj j).elim
      · exact old
    by_cases cx : c∈X
    · exact caOld.2 (Or.inr (Or.inl ⟨rfl,cx,sym caOld.1,b,bj,sym bcOld.1⟩))
    · exact bcOld.2 (Or.inr (Or.inr (Or.inl ⟨bj,⟨cx,sym caOld.1⟩,bcOld.1⟩)))
  have marked {i j k : V} (ij : Star J a i j) (jk : Graph E X J a j k) (ki : Graph E X J a k i) : False := by
    rcases ij with ⟨rfl,jj⟩|⟨rfl,ji⟩
    · exact anchored jj jk ki
    · exact anchored ji (sy ki) (sy jk)
  refine ⟨sy,loop,?_⟩
  intro i j k ij jk ki
  rcases ij with hit|old
  · exact marked hit jk ki
  rcases jk with hit|old'
  · exact marked hit ki (Or.inr old)
  rcases ki with hit|old''
  · exact marked hit (Or.inr old) (Or.inr old')
  · exact tf i j k old.1 old'.1 old''.1

theorem edit_support (sym : Symmetric E) (ax : a∈X) (disj : ∀ b∈J,b∉X) (non : ∀ b∈J,¬E a b)
    {i j : V} :
    (Star J a i j → ¬E i j ∧ ¬(i∈X ↔ j∈X)) ∧
    (Delete E X J a i j → E i j ∧ (i∈X ↔ j∈X)) := by
  constructor
  · rintro (⟨rfl,b⟩|⟨rfl,b⟩)
    · exact ⟨non _ b,fun h=>disj _ b (h.mp ax)⟩
    · exact ⟨fun h=>non _ b (sym h),fun h=>disj _ b (h.mpr ax)⟩
  · rintro (⟨rfl,x⟩|⟨rfl,x⟩|⟨b,n,e⟩|⟨b,n,e⟩)
    · exact ⟨x.2.1,iff_of_true ax x.1⟩
    · exact ⟨sym x.2.1,iff_of_true x.1 ax⟩
    · exact ⟨e,iff_of_false (disj _ b) n.1⟩
    · exact ⟨sym e,iff_of_false n.1 (disj _ b)⟩
end SparseHalfSuite.Cuts.Collective
#print axioms SparseHalfSuite.Cuts.Collective.graph_safe
#print axioms SparseHalfSuite.Cuts.Collective.edit_support
