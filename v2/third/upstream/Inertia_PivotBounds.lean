import Inertia_PivotCensus
namespace SparseHalfSuite.PivotCensus

def Below (x y : Nat×Nat×Nat) := x.2.1≤y.2.1 ∧ x.2.2≤y.2.2

theorem below_trans {x y z : Nat×Nat×Nat} (p : Below x y) (q : Below y z) : Below x z :=
  ⟨Nat.le_trans p.1 q.1,Nat.le_trans p.2 q.2⟩

theorem gather_entry (f : Nat→Nat×Nat×Nat) {xs : List Nat} {i : Nat} (h : i∈xs) :
    Below (f i) (gather xs f) := by
  induction xs with
  | nil => simp at h
  | cons j ys ih =>
    rcases List.mem_cons.mp h with eq|inside
    · subst i;exact ⟨Nat.le_max_right _ _,Nat.le_max_right _ _⟩
    · have low := ih inside
      exact ⟨Nat.le_trans low.1 (Nat.le_max_left _ _),Nat.le_trans low.2 (Nat.le_max_left _ _)⟩

attribute [local irreducible] table gather masks dots sizes in
theorem interface_bounds (r : Rows) (physical : r∈interfaces) :
    (table dots sizes r).1≤20 ∧ (table dots sizes r).2≤7 := by
  obtain ⟨ha,hb,ab,hc,bc,hd,cd,he,de,ae⟩ := (admissible r).mp physical
  have B := List.mem_filter.mpr ⟨hb,ab⟩
  have C := List.mem_filter.mpr ⟨hc,bc⟩
  have D := List.mem_filter.mpr ⟨hd,cd⟩
  have E : r.e∈masks.filter (fun m=>disjoint r.d m && disjoint r.a m) := List.mem_filter.mpr ⟨he,by simp [de,ae]⟩
  have h : Below (1,table dots sizes r) summary := by
    unfold summary
    apply below_trans _ (gather_entry _ ha)
    apply below_trans _ (gather_entry _ B)
    apply below_trans _ (gather_entry _ C)
    apply below_trans _ (gather_entry _ D)
    exact gather_entry (fun e=>(1, table dots sizes ⟨r.a,r.b,r.c,r.d,e⟩)) E
  rw [exact_pivots] at h
  exact h
end SparseHalfSuite.PivotCensus
#print axioms SparseHalfSuite.PivotCensus.below_trans
#print axioms SparseHalfSuite.PivotCensus.gather_entry
#print axioms SparseHalfSuite.PivotCensus.interface_bounds
