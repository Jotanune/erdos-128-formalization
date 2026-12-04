import Main_ForestDirectRows
namespace SparseHalfSuite.Cuts.DirectPanels
/-- Each row contains exact fractions. Malformed input, a zero denominator
or an unexpected number of fields invalidates the batch. -/
def readQuotient (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [a] => return (← a.toInt? : ℤ)
  | [a,b] =>
    let n ← a.toInt?
    let d ← b.toNat?
    if d=0 then none else return (n:ℚ)/(d:ℚ)
  | _ => none

def readDirectBox : List ℚ → Option OuterRecord
  | [a,b,c,d,e,f,g,h] => some ⟨a,b,c,d,e,f,g,h⟩
  | _ => none
def readRationalPanel : List ℚ → Option RationalPanel
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p] => some ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩
  | _ => none
def readParameters (p : RationalPanel) : List ℚ → Option PanelParameters
  | [a,b,c,d,e,f,g,h] => some ⟨p,a,b,c,d,e,f,g,h⟩
  | _ => none
def readMoment : List ℚ → Option MomentWitness
  | [a,b,c,d,e,f,g,h,i,j] => some ⟨a,b,c,d,e,f,g,h,i,j⟩
  | _ => none

def readDirectRow (s : String) : Option DirectRow := do
  match s.splitOn ";" with
  | [a,b,c,d,n] =>
    let parse (x : String) := (x.splitOn ",").mapM readQuotient
    return ⟨←readDirectBox (←parse a),←readParameters (←readRationalPanel (←parse b)) (←parse c),
      ←readMoment (←parse d),←n.toNat?⟩
  | _ => none

def readDirectTable (s : String) := (s.splitOn "|").mapM readDirectRow

def directTableCheck (s : String) (size : ℕ) : Bool :=
  match readDirectTable s with
  | some rows => decide (rows.length=size) && rows.all DirectRow.check
  | none => false

theorem decoded_direct_rows {s : String} {size : ℕ} (h : directTableCheck s size=true) :
    ∃ rows,readDirectTable s=some rows ∧ rows.length=size ∧ rows.all DirectRow.check=true := by
  cases a : readDirectTable s with
  | none => simp [directTableCheck,a] at h
  | some rows => exact ⟨rows,rfl,by simpa [directTableCheck,a] using h⟩
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.decoded_direct_rows
