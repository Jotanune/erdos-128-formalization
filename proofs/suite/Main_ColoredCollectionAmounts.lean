import Main_ColoredExpectedCollection
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

/-- Preserve every intermediate signed charge, including those from a
negative primitive in a row whose total physical price is nonnegative. -/
theorem fold_amount {α σ:Type} (step:σ→α→Option σ) (value:σ→ℝ) (cost:α→ℝ) (xs:List α) (a b:σ)
    (ok:xs.foldlM step a=some b) (paid:∀ x∈xs,∀ p q,step p x=some q→value q=value p+cost x):
    value b=value a+(xs.map cost).sum:=by
  induction xs generalizing a with
  | nil=>simp at ok;subst b;simp
  | cons x xs ih=>
    cases first:step a x with
    | none=>simp [first] at ok
    | some c=>
      have next:xs.foldlM step c=some b:=by simpa [first] using ok
      rw [ih c next (fun z hz=>paid z (List.mem_cons_of_mem _ hz)),paid x (by simp) _ _ first]
      simp [add_assoc]

theorem fold_size {α:Type} (step:Weights→α→Option Weights) (xs:List α) (a b:Weights)
    (ok:xs.foldlM step a=some b) (sized:∀ x∈xs,∀ p q,step p x=some q→q.size=p.size):
    b.size=a.size:=by
  induction xs generalizing a with
  | nil=>simp at ok;subst b;rfl
  | cons x xs ih=>
    cases first:step a x with
    | none=>simp [first] at ok
    | some c=>
      have next:xs.foldlM step c=some b:=by simpa [first] using ok
      exact (ih c next (fun z hz=>sized z (List.mem_cons_of_mem _ hz))).trans (sized x (by simp) a c first)

theorem fold_entries {α:Type} (entries:α→Option (List Entry)) (u:Int) (hu:0<u)
    {n:Nat} (H:Fin n→ℝ) (xs:List α) (a b:Weights) (shape:a.size=n)
    (ok:xs.foldlM (fun t x=>do collectEntries u (←entries x) t) a=some b):
    b.size=n ∧ ledgerValue H u b=ledgerValue H u a+
      (xs.map (fun x=>((entries x).getD []).map (entryValue H) |>.sum)).sum:=by
  induction xs generalizing a with
  | nil=>simp at ok;subst b;exact ⟨shape,by simp⟩
  | cons x xs ih=>
    cases list:entries x with
    | none=>simp [list] at ok
    | some es=>
      cases first:collectEntries u es a with
      | none=>simp [list,first] at ok
      | some mid=>
        have next:xs.foldlM (fun t x=>do collectEntries u (←entries x) t) mid=some b:=by
          simpa [list,first] using ok
        obtain ⟨sz,pay⟩:=ih mid ((collected_entries hu es a mid first).1.trans shape) next
        refine ⟨sz,?_⟩
        rw [pay,collection_value H hu es a mid shape first]
        simp [list,add_assoc]

end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.fold_amount
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.fold_size
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.fold_entries
