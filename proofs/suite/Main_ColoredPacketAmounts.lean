import Main_ColoredCollectionAmounts
import Main_ColoredCollectionReader
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

def gramLine (line:String):Option (List Entry):=do
  let [head,packed]:=line.splitOn "@" | none
  let [offset,n,div,scale]←ints head | none
  guard (0≤offset ∧ 0<n)
  let v←parseInts packed
  gramEntries offset.toNat n.toNat div scale v

def lowerLine (tables:Array (Option LowerTable)) (line:String):Option (List Entry):=do
  let [head,topS,weightS,priceS]:=line.splitOn "@" | none
  let [tab,offset,rawDen,common,multDen]←ints head | none
  guard (0≤tab ∧ 0≤offset)
  let opt←tables[tab.toNat]?
  let t←opt
  let upper←parseInts topS
  let weights←parseInts weightS
  let prices←parseInts priceS
  guard (projectionWeights weights t.rowDiv prices multDen common)
  projectionEntries offset.toNat rawDen common upper t.owners t.cols prices

theorem gram_fold (s:String) (u:Int) (a:Weights):
    collectGrams s u a=(items s "|").foldlM (fun t l=>do collectEntries u (←gramLine l) t) a:=by
  unfold collectGrams
  apply congrArg (fun step:Weights→String→Option Weights=>(items s "|").foldlM step a)
  funext t l
  rcases h:l.splitOn "@" with _|⟨a,_|⟨b,_|rest⟩⟩ <;> simp only [gramLine,h] <;> try rfl
  cases v:ints a with
  | none=>rfl
  | some vs=>
    rcases vs with _|⟨x,_|⟨n,_|⟨d,_|⟨z,_|rest⟩⟩⟩⟩ <;> try rfl
    by_cases okay:0≤x ∧ 0<n
    · cases hp:parseInts b <;> simp [guard,okay,hp]
    · simp [guard,okay,Alternative.failure]

theorem gram_account {n:Nat} (H:Fin n→ℝ) {u:Int} (hu:0<u)
    (s:String) (a b:Weights) (shape:a.size=n) (ok:collectGrams s u a=some b):
    b.size=n ∧ ledgerValue H u b=ledgerValue H u a+
      ((items s "|").map (fun x=>(((gramLine x).getD []).map (entryValue H)).sum)).sum:=by
  rw [gram_fold] at ok
  exact fold_entries gramLine u hu H _ a b shape ok
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.gram_fold
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.gram_account
