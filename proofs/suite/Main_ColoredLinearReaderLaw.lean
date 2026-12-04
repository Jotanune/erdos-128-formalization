import Main_ColoredFamilyPrice
import Main_ColoredCollectionAmounts
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open IntegerLedger

theorem formula_decoded (axes:List Axis) (idx:Fin 17) (f:Formula) (line:String)
    (ok:formulaGroup axes idx f line=true):
    ∃ (dS flagS termS:String) (d:Int) (flags:Column) (ts:List LinearTerm),
      line.splitOn "@"=[dS,flagS,termS] ∧ dS.toInt?=some d ∧ oneColumn flagS=some flags ∧
      (items termS ";").mapM formulaTerm=some ts ∧ 0<d ∧ checkedTerms axes idx f ts=true ∧
      ∀ e∈flags,0<e.2 ∧ ∀ a∈nonzeroAxes axes idx f,e.1<a.width:=by
  rcases parts:line.splitOn "@" with _|⟨ds,_|⟨fs,_|⟨ss,_|rest⟩⟩⟩ <;> simp only [formulaGroup,parts] at ok <;> try contradiction
  cases hd:ds.toInt? with
  | none=>simp [hd] at ok
  | some d=>
    cases hc:oneColumn fs with
    | none=>simp [hd,hc] at ok
    | some flags=>
      cases ht:(items ss ";").mapM formulaTerm with
      | none=>simp [hd,hc,ht] at ok
      | some ts=>
        simp [hd,hc,ht,pure,bind,List.all_eq_true] at ok
        refine ⟨ds,fs,ss,d,flags,ts,rfl,hd,hc,ht,ok.1.1,ok.1.2,?_⟩
        rintro ⟨j,v⟩ he
        obtain ⟨pos,scope⟩:=ok.2 j v he
        refine ⟨pos,?_⟩
        intro a ha
        have mem:=List.mem_filter.mp ha
        exact (scope a mem.1).resolve_left (of_decide_eq_true mem.2)

theorem parsed_fold {α β σ:Type} (parse:α→Option β) (step:σ→β→Option σ) (xs:List α) (vs:List β)
    (ok:xs.mapM parse=some vs) (start:σ):
    xs.foldlM (fun a x=>do step a (←parse x)) start=vs.foldlM step start:=by
  induction xs generalizing vs start with
  | nil=>simp at ok;subst vs;rfl
  | cons h t ih=>
    cases head:parse h with
    | none=>simp [List.mapM_cons,head] at ok
    | some v=>
      cases tail:t.mapM parse with
      | none=>simp [List.mapM_cons,head,tail] at ok
      | some ys=>
        have eq:v::ys=vs:=by simpa [List.mapM_cons,head,tail] using ok
        subst vs
        cases first:step start v with
        | none=>simp [head,first]
        | some a=>simpa [head,first] using ih ys tail a

def typedLinear (u den:Int) (fs:Column) (ts:List LinearTerm) (w:Weights):Option Weights:=
  ts.foldlM (fun a t=>do collectEntries u (←applyLinear t.offset den t.divisor t.numerator t.denominator fs) a) w

theorem typed_cost {n:Nat} (H:Fin n→ℝ) (u den:Int) (hu:0<u) (fs:Column) (ts:List LinearTerm)
    (a b:Weights) (shape:a.size=n) (ok:typedLinear u den fs ts a=some b):
    b.size=n ∧ ledgerValue H u b=ledgerValue H u a+
      (ts.map (fun t=>((t.entries den fs).map (entryValue H)).sum)).sum:=by
  induction ts generalizing a with
  | nil=>simp [typedLinear] at ok;subst b;exact ⟨shape,by simp⟩
  | cons t ys ih=>
    cases first:applyLinear t.offset den t.divisor t.numerator t.denominator fs with
    | none=>simp [typedLinear,first] at ok
    | some es=>
      cases pay:collectEntries u es a with
      | none=>simp [typedLinear,first,pay] at ok
      | some c=>
        have remain:typedLinear u den fs ys c=some b:=by simpa [typedLinear,first,pay] using ok
        obtain ⟨len,exactCost⟩:=ih c ((collected_entries hu es a c pay).1.trans shape) remain
        have same:=(term_entries t den fs es first).1
        refine ⟨len,?_⟩
        rw [exactCost,collection_value H hu es a c shape pay,same]
        simp [add_assoc]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.formula_decoded
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.parsed_fold
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.typed_cost
