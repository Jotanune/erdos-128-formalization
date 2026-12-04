import Main_ColoredExpectedCollection
open Finset
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

noncomputable def extendedField {n:Nat} (H:Fin n→ℝ) (k:Nat):ℝ:=if h:k<n then H ⟨k,h⟩ else 0
structure LinearTerm where
  offset:Int
  divisor:Int
  numerator:Int
  denominator:Int
  deriving Inhabited

def LinearTerm.entries (t:LinearTerm) (den:Int) (flags:Column):List Entry:=
  flags.map (fun a=>⟨t.offset.toNat+a.1,a.2*t.numerator,den*t.divisor*t.denominator⟩)

def LinearTerm.flagged (t:LinearTerm) (den:Int) (a:Nat×Int):Option Entry:=
  do
    guard (0≤a.2)
    return ⟨t.offset.toNat+a.1,a.2*t.numerator,den*t.divisor*t.denominator⟩

theorem flag_list (t:LinearTerm) (den:Int) (flags:Column) (es:List Entry)
    (ok:flags.mapM (t.flagged den)=some es):
    es=t.entries den flags ∧ ∀ a∈flags,0≤a.2:=by
  induction flags generalizing es with
  | nil=>simp [LinearTerm.entries] at ok ⊢;exact ok
  | cons a xs ih=>
    rcases a with ⟨j,w⟩
    by_cases non:0≤w
    · cases tail:xs.mapM (t.flagged den) with
      | none=>simp [List.mapM_cons,LinearTerm.flagged,guard,Alternative.failure,non,tail] at ok
      | some ys=>
        have lower:=ih ys tail
        simp only [List.mapM_cons,LinearTerm.flagged,guard,Alternative.failure,non,if_true,Option.bind_some,tail] at ok
        have become : _::ys=es:=Option.some.inj ok
        subst es
        refine ⟨?_,?_⟩
        · rw [lower.1];rfl
        · intro a ha;rcases List.mem_cons.mp ha with h|h
          · simpa [h] using non
          · exact lower.2 a h
    · simp [List.mapM_cons,LinearTerm.flagged,guard,Alternative.failure,non] at ok

theorem term_entries (t:LinearTerm) (den:Int) (flags:Column) (es:List Entry)
    (ok:applyLinear t.offset den t.divisor t.numerator t.denominator flags=some es):
    es=t.entries den flags ∧ 0<den ∧ ∀ a∈flags,0≤a.2:=by
  by_cases start:0≤t.offset ∧ 0<den ∧ 0<t.divisor ∧ 0<t.denominator
  · have eq:flags.mapM (t.flagged den)=some es:=by
      simpa [applyLinear,LinearTerm.flagged,guard,start,Alternative.failure] using ok
    have vals:=flag_list t den flags es eq
    exact ⟨vals.1,start.2.1,vals.2⟩
  · simp [applyLinear,start,guard,Alternative.failure] at ok

noncomputable def LinearTerm.price {n:Nat} (t:LinearTerm) (H:Fin n→ℝ) (j:Nat):ℝ:=
  ((t.numerator:ℝ)/t.denominator)*(extendedField H (t.offset.toNat+j)/(t.divisor:ℝ))

theorem term_price {n:Nat} (H:Fin n→ℝ) (t:LinearTerm) (den:Int) (flags:Column):
    ((t.entries den flags).map (entryValue H)).sum=
      (flags.map (fun a=>((a.2:ℝ)/den)*t.price H a.1)).sum:=by
  apply congrArg List.sum
  simp only [LinearTerm.entries,List.map_map]
  apply List.map_congr_left
  intro a _
  rcases a with ⟨j,v⟩
  by_cases within:t.offset.toNat+j<n <;>
    simp [entryValue,extendedField,LinearTerm.price,Function.comp_def,within]
  ring

theorem swap_charges {n:Nat} (H:Fin n→ℝ) (ts:List LinearTerm) (flags:Column) (den:Int):
    (ts.map (fun t=>((t.entries den flags).map (entryValue H)).sum)).sum=
    (flags.map (fun a=>((a.2:ℝ)/den)*(ts.map (fun t=>t.price H a.1)).sum)).sum:=by
  have pairSum (f g:LinearTerm→ℝ) (ys:List LinearTerm):
      (ys.map (fun q=>f q+g q)).sum=(ys.map f).sum+(ys.map g).sum:=by
    induction ys with
    | nil=>simp
    | cons h t ht=>simp only [List.map_cons,List.sum_cons,ht];ring
  have scaleSum (m:ℝ) (f:LinearTerm→ℝ) (ys:List LinearTerm):
      (ys.map (fun q=>m*f q)).sum=m*(ys.map f).sum:=by
    induction ys with
    | nil=>simp
    | cons h t ht=>simp only [List.map_cons,List.sum_cons,ht,mul_add]
  induction flags with
  | nil=>simp [LinearTerm.entries]
  | cons a flags ih=>
    simp only [term_price,List.map_cons,List.sum_cons] at ih ⊢
    rw [pairSum,scaleSum,ih]
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.flag_list
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.term_entries
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.term_price
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.swap_charges
