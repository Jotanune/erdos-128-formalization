import Rigidity_OccurrenceCensus

open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third
open Minimum PathStructure DegreeReduction SecondOccurrence
noncomputable section
variable {I J A B : Type} {E : I → I → Prop}

/-- Only incidence is used. It is important that the graph may be countable. -/
def MaximalTF (E : I → I → Prop) : Prop :=
  ∀ x y, x≠y → ¬E x y → ∃ z,E x z ∧ E y z

def ContainsChvatal (E : I → I → Prop) : Prop :=
  ∃ t : Fin 12 → I, ∀ i j,j∈ChvatalModel.near i ↔ E (t i) (t j)

def ThreeColours (E : I → I → Prop) : Prop :=
  ∃ c : I → Fin 3, ∀ x y,c x=c y → ¬E x y

theorem simultaneous {f : I → A} {g : I → B} (a : ∃ x y,f x ≠ f y)
    (b : ∃ x y,g x ≠ g y) : ∃ x y,f x ≠ f y ∧ g x ≠ g y := by
  by_contra miss
  obtain ⟨x,y,diff⟩ := a
  have force (u v) (d : f u ≠ f v) : g u = g v := by
    by_contra no
    exact miss ⟨u,v,d,no⟩
  have constant (z) : g z = g x := by
    by_cases h : f z = f x
    · exact (force z y (h ▸ diff)).trans (force x y diff).symm
    · exact force z x h
  obtain ⟨u,v,d⟩ := b
  exact d ((constant u).trans (constant v).symm)

def Moves (E : I → I → Prop) (φ : I → J) (o : J) (q : Bool → J) : Prop :=
  ∃ z z' x s, φ z=o ∧ φ z'=o ∧ φ x=q s ∧ E z x ∧ ¬ E z' x

theorem activity_moves (sy : Symmetric E) (tf : TriangleFree E)
    {φ : I → J} {o : J} {q : Bool → J}
    (touch : ∀ s x,φ x=q s → ∃ z,φ z=o ∧ E z x)
    (active : ∃ x y,φ x=q false ∧ φ y=q true ∧ E x y) : Moves E φ o q := by
  obtain ⟨x,y,hx,hy,e⟩:=active
  obtain ⟨z,hz,a⟩:=touch false x hx
  obtain ⟨w,hw,b⟩:=touch true y hy
  exact ⟨z,w,x,false,hz,hw,hx,a,fun h => tf w x y h e (sy b)⟩

def rowOn (E : I → I → Prop) (φ : I → J) (q : Bool → J) (z : I) : Set I :=
  {x | (∃ s, φ x=q s) ∧ E z x}

theorem opposed_edge (sy : Symmetric E) (tf : TriangleFree E) (maxi : MaximalTF E)
    {φ : I → J} {o : J} {q : Bool → J}
    (distinct : ∀ s,o ≠ q s)
    (only : ∀ s z x y,φ z=o → φ x=q s → E z y → E x y → φ y=q (!s))
    (h : Bool → I) (hub : ∀ s,φ (h s)=o)
    (diff : rowOn E φ q (h false) ≠ rowOn E φ q (h true)) :
    ∃ (v : Bool → I) (b : Bool),(∀ s,φ (v s)=q s) ∧ E (v false) (v true) ∧
      ∀ s z,E (h z) (v s) ↔ s=xor b z := by
  have first : ∃ x s j,φ x=q s ∧ E (h j) x ∧ ¬ E (h (!j)) x := by
    by_contra miss
    apply diff
    ext x
    constructor
    · rintro ⟨⟨s,hx⟩,e⟩
      exact ⟨⟨s,hx⟩,Classical.byContradiction fun no => miss ⟨x,s,false,hx,e,no⟩⟩
    · rintro ⟨⟨s,hx⟩,e⟩
      exact ⟨⟨s,hx⟩,Classical.byContradiction fun no => miss ⟨x,s,true,hx,e,no⟩⟩
  obtain ⟨x,s,j,hx,e,off⟩:=first
  have ne : h (!j) ≠ x := fun hit => distinct s ((hub _).symm.trans ((congrArg φ hit).trans hx))
  obtain ⟨y,a,xy⟩:=maxi _ _ ne off
  have hy:=only s _ _ _ (hub _) hx a xy
  have away : ¬ E (h j) y := fun b => tf _ _ _ e xy (sy b)
  let v (k : Bool) := if k=s then x else y
  refine ⟨v,xor s j,?_,?_,?_⟩
  · intro k
    cases s <;> cases k <;> simp [v,hx,hy]
  · cases s <;> first | exact xy | exact sy xy
  · intro u z
    cases s <;> cases j <;> cases u <;> cases z <;> simp_all only [v,Bool.not_false,Bool.not_true,
      if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,Bool.xor_false,Bool.xor_true,
      e,off,away,a,eq_self,not_false_eq_true]

theorem signatures (sy : Symmetric E) (tf : TriangleFree E) (maxi : MaximalTF E)
    {φ : I → J} {o : J} {q : Bool → Bool → J}
    (distinct : ∀ e s,o ≠ q e s)
    (only : ∀ e s z x y,φ z=o → φ x=q e s → E z y → E x y → φ y=q e (!s))
    (change : ∀ e,Moves E φ o (q e)) :
    ∃ (v : Bool → Bool → I) (h : Bool → I) (b₀ b₁ : Bool),
      (∀ e s,φ (v e s)=q e s) ∧ (∀ e,E (v e false) (v e true)) ∧ (∀ j,φ (h j)=o) ∧
      ∀ e s j,E (h j) (v e s) ↔ s=phase b₀ b₁ e j := by
  let f (e : Bool) (z : {i // φ i=o}) := rowOn E φ (q e) z.val
  have varying e : ∃ z z',f e z ≠ f e z' := by
    obtain ⟨z,z',x,s,hz,hz',hx,yes,no⟩:=change e
    refine ⟨⟨z,hz⟩,⟨z',hz'⟩,?_⟩
    intro eq
    have mem : x ∈ f e ⟨z,hz⟩ := ⟨⟨s,hx⟩,yes⟩
    rw [eq] at mem
    exact no mem.2
  obtain ⟨z,z',a,b⟩:=simultaneous (varying false) (varying true)
  let h (s : Bool) := if s then z'.val else z.val
  have hub s : φ (h s)=o := by cases s <;> first | exact z.property | exact z'.property
  have diff e : rowOn E φ (q e) (h false) ≠ rowOn E φ (q e) (h true) := by
    cases e
    · exact a
    · exact b
  choose v phaseBit loc edge bits using fun e =>
    opposed_edge sy tf maxi (distinct e) (only e) h hub (diff e)
  refine ⟨v,h,phaseBit false,phaseBit true,loc,edge,hub,?_⟩
  intro e
  cases e <;> exact bits _
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.simultaneous
#print axioms SparseHalfSuite.Graphon.Third.activity_moves
#print axioms SparseHalfSuite.Graphon.Third.opposed_edge
#print axioms SparseHalfSuite.Graphon.Third.signatures
