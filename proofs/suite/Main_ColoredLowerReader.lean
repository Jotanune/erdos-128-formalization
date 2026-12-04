import Main_ColoredPacketAmounts
namespace SparseHalfSuite.ColoredCuts.IntegerLedger

theorem lower_fold (tables:Array (Option LowerTable)) (s:String) (u:Int) (a:Weights):
    collectLower tables s u a=(items s "|").foldlM (fun w l=>do collectEntries u (←lowerLine tables l) w) a:=by
  unfold collectLower
  apply congrArg (fun step:Weights→String→Option Weights=>(items s "|").foldlM step a)
  funext t l
  rcases h:l.splitOn "@" with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|rest⟩⟩⟩⟩ <;> simp only [lowerLine,h] <;> try rfl
  cases v:ints a with
  | none=>rfl
  | some vs=>
    rcases vs with _|⟨q,_|⟨x,_|⟨p,_|⟨m,_|⟨z,_|rest⟩⟩⟩⟩⟩ <;> try rfl
    by_cases valid:0≤q ∧ 0≤x
    · simp [guard,valid,Option.bind_assoc]
    · simp [guard,valid,Alternative.failure]

theorem lower_account {n:Nat} (H:Fin n→ℝ) {u:Int} (hu:0<u)
    (tables:Array (Option LowerTable)) (s:String) (a b:Weights) (shape:a.size=n)
    (ok:collectLower tables s u a=some b):
    b.size=n ∧ ledgerValue H u b=ledgerValue H u a+
      ((items s "|").map (fun x=>(((lowerLine tables x).getD []).map (entryValue H)).sum)).sum:=by
  rw [lower_fold] at ok
  exact fold_entries (lowerLine tables) u hu H _ a b shape ok
end SparseHalfSuite.ColoredCuts.IntegerLedger
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.lower_fold
#print axioms SparseHalfSuite.ColoredCuts.IntegerLedger.lower_account
