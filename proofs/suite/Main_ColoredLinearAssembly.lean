import Main_ColoredLinearReaderLaw
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open IntegerLedger

def termStep (u d:Int) (flags:Column) (a:Weights) (term:String):Option Weights:=do
  let [offset,div,r,s]←ints term | none
  let es←applyLinear offset d div r s flags
  collectEntries u es a

def lineStep (u:Int) (a:Weights) (line:String):Option Weights:=do
  let [ds,fs,ss]:=line.splitOn "@" | none
  let den←ds.toInt?
  let flags←oneColumn fs
  (items ss ";").foldlM (termStep u den flags) a

theorem raw_term_step (u den:Int) (fs:Column) (a:Weights) (x:String):
    termStep u den fs a x=(do
      let t←formulaTerm x
      let es←applyLinear t.offset den t.divisor t.numerator t.denominator fs
      collectEntries u es a):=by
  cases h:ints x with
  | none=>simp [termStep,formulaTerm,h]
  | some xs=>rcases xs with _|⟨o,_|⟨d,_|⟨p,_|⟨q,_|rest⟩⟩⟩⟩ <;> simp [termStep,formulaTerm,h]

theorem signed_line {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (f:Formula) (line:String)
    (admissible:formulaGroup axes idx f line=true) {u:Int} (hu:0<u)
    (a b:Weights) (shape:a.size=n) (ok:lineStep u a line=some b)
    (sign:∀ j,(∀ axis∈nonzeroAxes axes idx f,j<axis.width)→0≤formulaBill H axes idx f j):
    b.size=n ∧ ledgerValue H u a≤ledgerValue H u b:=by
  obtain ⟨ds,fs,ss,d,flags,raw,h,h₁,h₂,h₃,pos,coeff,good⟩:=formula_decoded axes idx f line admissible
  have act:(items ss ";").foldlM (termStep u d flags) a=some b:=by simpa only [lineStep,h,h₁,h₂,Option.bind_some] using ok
  have step:termStep u d flags=(fun z x=>do
      let t←formulaTerm x
      let es←applyLinear t.offset d t.divisor t.numerator t.denominator flags
      collectEntries u es z):=funext (fun z=>funext (fun x=>raw_term_step u d flags z x))
  rw [step,parsed_fold formulaTerm (fun z t=>do collectEntries u (←applyLinear t.offset d t.divisor t.numerator t.denominator flags) z)
      _ _ h₃ a] at act
  obtain ⟨dim,pay⟩:=typed_cost H u d hu flags raw a b shape act
  refine ⟨dim,?_⟩
  rw [pay]
  exact le_add_of_nonneg_right (signed_flag_nonnegative H axes idx f raw coeff flags d pos
    (fun e he=>(good e he).1.le) (fun e he=>sign e.1 (good e he).2))

theorem linear_tape_price {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (fs:List Formula) (s:String)
    (registered:formulaTape idx axes fs s=true) {u:Int} (hu:0<u) (a b:Weights) (shape:a.size=n)
    (ok:collectLinear s u a=some b)
    (physical:∀ f∈fs,∀ j,(∀ axis∈nonzeroAxes axes idx f,j<axis.width)→0≤formulaBill H axes idx f j):
    b.size=n ∧ ledgerValue H u a≤ledgerValue H u b:=by
  have fold:(items s "|").foldlM (lineStep u) a=some b:=ok
  obtain ⟨size,pass⟩:=formula_flags idx axes fs s registered
  let rows:=items s "|"
  change rows.foldlM (lineStep u) a=some b at fold
  change fs.length=rows.length at size
  change ∀ p∈fs.zip rows,formulaGroup axes idx p.1 p.2=true at pass
  clear_value rows
  clear registered ok
  induction fs generalizing rows a with
  | nil=>
    cases rows with
    | nil=>simp at fold;subst b;exact ⟨shape,le_rfl⟩
    | cons h t=>simp at size
  | cons f tail ih=>
    cases rows with
    | nil=>simp at size
    | cons l rest=>
      have check:=pass (f,l) (by simp)
      cases st:lineStep u a l with
      | none=>simp [st] at fold
      | some mid=>
        have full:=signed_line H axes idx f l check hu a mid shape st (physical f (by simp))
        have next:rest.foldlM (lineStep u) mid=some b:=by simpa [st] using fold
        have result:=ih (a:=mid) full.1 (fun t ht=>physical t (List.mem_cons_of_mem _ ht)) rest next
          (by simpa using size) (fun p hp=>pass p (List.mem_cons_of_mem _ hp))
        exact ⟨result.1,full.2.trans result.2⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.raw_term_step
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_line
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.linear_tape_price
