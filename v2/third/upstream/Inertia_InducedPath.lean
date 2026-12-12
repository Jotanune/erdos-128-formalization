import Mathlib.Logic.Relation
namespace SparseHalfSuite.PathStructure
variable {V : Type} {E : V → V → Prop}

/-- Only the three nonconsecutive pairs need explicit distinctness. Loops are excluded. -/
def NoInducedFour (E : V → V → Prop) : Prop :=
  ∀ a b c d, a≠c → a≠d → b≠d → E a b → E b c → E c d →
    ¬E a c → ¬E a d → ¬E b d → False

def TriangleFree (E : V → V → Prop) : Prop := ∀ a b c,E a b → E b c → ¬E c a
def Twins (E : V → V → Prop) (i j : V) := ∀ k,E i k ↔ E j k

theorem common_neighbor_twins (sym : Symmetric E)
    (tf : TriangleFree E) (no : NoInducedFour E) {u v k : V} (uk : E u k) (vk : E v k) :
    Twins E u v := by
  classical
  by_cases same : u=v
  · subst same;intro _;rfl
  have forward {a b : V} (ab : a≠b) (ak : E a k) (bk : E b k) (j : V) (aj : E a j) : E b j := by
    apply Classical.byContradiction
    intro miss
    have non : ¬ E a b := tf b k a bk (sym ak)
    have jk : j≠k := fun eq=>miss (eq ▸ bk)
    have jb : j≠b := fun eq=>non (eq ▸ aj)
    have chord : ¬E j k := tf k a j (sym ak) aj
    exact no j a k b jk jb ab (sym aj) ak (sym bk) chord (fun x=>miss (sym x)) non
  intro j
  exact ⟨forward same uk vk j,forward (Ne.symm same) vk uk j⟩

theorem connected_classification [Nonempty V] (sym : Symmetric E) (loop : Irreflexive E)
    (tf : TriangleFree E) (no : NoInducedFour E) (connected : ∀ a b,Relation.ReflTransGen E a b) :
    (∃ u : V,∀ i,i=u) ∨ ∃ side : V → Prop,(∃ i,side i) ∧ (∃ i,¬side i) ∧
      ∀ i j,E i j ↔ (side i ∧ ¬side j) ∨ (¬side i ∧ side j) := by
  classical
  let u := Classical.choice (inferInstance : Nonempty V)
  by_cases h : ∃ z,E u z
  · obtain ⟨z,uz⟩ := h
    let side := E u
    have classes v : Twins E v u ∨ Twins E v z := by
      have reach := connected u v
      induction reach with
      | refl => exact Or.inl (fun _=>Iff.rfl)
      | tail tail edge ih =>
        rcases ih with a|b
        · exact Or.inr (common_neighbor_twins sym tf no (sym ((a _).mp edge)) (sym uz))
        · exact Or.inl (common_neighbor_twins sym tf no (sym ((b _).mp edge)) uz)
    have across v : E z v ↔ ¬side v := by
      rcases classes v with a|b
      · have zv := sym ((a z).mpr uz)
        have notside : ¬side v := fun uv=>loop u ((a u).mp (sym uv))
        exact ⟨fun _=>notside,fun _=>zv⟩
      · have yes : side v := sym ((b u).mpr (sym uz))
        have noedge : ¬ E z v := fun zv=>loop z ((b z).mp (sym zv))
        exact ⟨fun zv=>(noedge zv).elim,fun neg=>(neg yes).elim⟩
    refine Or.inr ⟨side,⟨z,uz⟩,⟨u,loop u⟩,fun i j=>?_⟩
    rcases classes i with a|b
    · have hnot : ¬side i := fun e=>loop u ((a u).mp (sym e))
      simp [hnot];exact a j
    · have yes : side i := sym ((b u).mpr (sym uz))
      simp [yes];exact (b j).trans (across j)
  · refine Or.inl ⟨u,fun i=>?_⟩
    have path := connected u i
    induction path with
    | refl => rfl
    | tail _ edge ih => exact (h ⟨_,ih ▸ edge⟩).elim
end SparseHalfSuite.PathStructure
#print axioms SparseHalfSuite.PathStructure.common_neighbor_twins
#print axioms SparseHalfSuite.PathStructure.connected_classification
