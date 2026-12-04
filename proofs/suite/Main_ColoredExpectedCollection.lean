import Main_ColoredOrbitHistogram
open Finset
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

noncomputable def ledgerValue {n:Nat} (H:Fin n→ℝ) (u:Int) (a:Weights):ℝ:=
  ∑ j:Fin n,(atW a j:ℝ)/u*H j

noncomputable def entryValue {n:Nat} (H:Fin n→ℝ) (e:Entry):ℝ:=
  if hi:e.coordinate<n then ((e.numerator:ℝ)/e.denominator)*H ⟨e.coordinate,hi⟩ else 0

theorem single_charge {n:Nat} (H:Fin n→ℝ) (e:Entry):
    (∑ j:Fin n,contribution j e*H j)=entryValue H e:=by
  classical
  by_cases hi:e.coordinate<n
  · let t:Fin n:=⟨e.coordinate,hi⟩
    have parts (j:Fin n):contribution j e*H j=(if j=t then ((e.numerator:ℝ)/e.denominator)*H j else 0):=by
      by_cases eq:j=t
      · subst j;simp [contribution,t]
      · have neq:e.coordinate≠j.val:=fun h=>eq (Fin.ext h.symm)
        simp [contribution,eq,neq]
    simp_rw [parts];simp [entryValue,hi,t]
  · have zero (j:Fin n):e.coordinate≠j.val:=fun h=>hi (h▸j.isLt)
    simp [contribution,zero,entryValue,hi]

theorem list_charge {n:Nat} (H:Fin n→ℝ) (es:List Entry):
    (∑ j:Fin n,(es.map (contribution j)).sum*H j)=(es.map (entryValue H)).sum:=by
  induction es with
  | nil=>simp
  | cons h t ih=>simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,single_charge,ih]

/-- Accounting identity for physical expectations of arbitrary primitive columns.
The same identity accounts for diagonal and doubled off-diagonal entries. -/
theorem collection_value {n:Nat} (H:Fin n→ℝ) {u:Int} (hu:0<u)
    (es:List Entry) (a b:Weights) (size:a.size=n) (ok:collectEntries u es a=some b):
    ledgerValue H u b=ledgerValue H u a+(es.map (entryValue H)).sum:=by
  obtain ⟨_,charge⟩:=collected_entries hu es a b ok
  have item (j:Fin n):(atW b j:ℝ)/u=(atW a j:ℝ)/u+(es.map (contribution j)).sum:=
    charge j (size.symm▸j.isLt)
  unfold ledgerValue
  simp_rw [item,add_mul]
  rw [sum_add_distrib,list_charge]

theorem group_fold {α σ:Type} (step:σ→α→Option σ) (value:σ→ℝ) (xs:List α) (a b:σ)
    (ok:xs.foldlM step a=some b) (increases:∀ x∈xs,∀ p q,step p x=some q→value p≤value q):
    value a≤value b:=by
  induction xs generalizing a with
  | nil=>simp at ok;subst b;exact le_rfl
  | cons x xs ih=>
    cases first:step a x with
    | none=>simp [first] at ok
    | some c=>
      have next:xs.foldlM step c=some b:=by simpa [first] using ok
      exact (increases x (by simp) a c first).trans
        (ih c next (fun t ht=>increases t (List.mem_cons_of_mem _ ht)))

end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.single_charge
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.list_charge
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.collection_value
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.group_fold
