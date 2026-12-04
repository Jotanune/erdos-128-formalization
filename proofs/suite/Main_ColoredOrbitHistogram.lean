import Main_ColoredCollectionProgram
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

def atW (a:Weights) (k:Nat):Int:=a[k]?.getD 0

def incidence (k:Nat) (l:Column):Int:=(l.map (fun x=>if x.1=k then x.2 else 0)).sum

def addColumn : Column → Weights → Weights
  | [],a=>a
  | (j,q)::t,a=>addColumn t (a.modify j (·+q))

theorem addColumn_size (c:Column) (a:Weights):(addColumn c a).size=a.size:=by
  induction c generalizing a with
  | nil=>rfl
  | cons p tail ih=>rcases p with ⟨j,q⟩;simp only [addColumn,ih,Array.size_modify]

theorem modify_at (a:Weights) (j k:Nat) (q:Int) (hk:k<a.size):
    atW (a.modify j (·+q)) k=atW a k+(if j=k then q else 0):=by
  by_cases eq:j=k <;> simp [atW,Array.getElem?_modify,eq,getElem?_pos a k hk]

theorem addColumn_at (c:Column) (a:Weights) {k:Nat} (bound:k<a.size):
    atW (addColumn c a) k=atW a k+incidence k c:=by
  induction c generalizing a with
  | nil=>simp [addColumn,incidence]
  | cons p tail ih=>
    rcases p with ⟨j,q⟩
    rw [addColumn,ih _ (by simpa using bound),modify_at _ _ _ _ bound]
    simp [incidence,add_assoc]

def histogram (n:Nat) (c:Column):Weights:=addColumn c (Array.replicate n 0)

theorem histogram_at (n:Nat) (c:Column) {k:Nat} (h:k<n):atW (histogram n c) k=incidence k c:=by
  unfold histogram
  rw [addColumn_at _ _ (by simpa using h)]
  simp [atW,getElem?_pos (Array.replicate n (0:Int)) k (by simpa using h)]

noncomputable def contribution (k:Nat) (e:Entry):ℝ:=if e.coordinate=k then (e.numerator:ℝ)/e.denominator else 0

theorem collected_entries {u:Int} (hu:0<u) (es:List Entry) (a b:Weights)
    (ok:collectEntries u es a=some b):b.size=a.size ∧
    ∀ k,k<a.size→(atW b k:ℝ)/u=(atW a k:ℝ)/u+(es.map (contribution k)).sum:=by
  induction es generalizing a b with
  | nil=>
    simp [collectEntries] at ok
    subst b;simp
  | cons e es ih=>
    simp only [collectEntries,List.foldlM_cons] at ok
    by_cases valid:e.coordinate<a.size
    · cases bill:scaled u e with
      | none=>simp [valid,bill,guard,Option.bind] at ok
      | some v=>
        have recur:collectEntries u es (a.modify e.coordinate (·+v))=some b:=by
          simpa [collectEntries,valid,bill,guard,Option.bind] using ok
        obtain ⟨sz,p⟩:=ih _ _ recur
        refine ⟨sz.trans Array.size_modify,?_⟩
        intro k hk
        have pay:=p k (by simpa using hk)
        rw [modify_at _ _ _ _ hk] at pay
        have billReal:=scaled_value bill hu
        by_cases hit:e.coordinate=k <;>
          simp [contribution,hit,add_div,billReal,add_assoc] at pay ⊢ <;> exact pay
    · simp [valid,guard,Alternative.failure,Option.bind] at ok
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.addColumn_size
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.modify_at
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.addColumn_at
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.histogram_at
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.collected_entries
