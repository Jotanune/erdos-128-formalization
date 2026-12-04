import Main_ForestDirectSplit
namespace SparseHalfSuite.Cuts.DirectPanels

def readPanelTree : ℕ → List String → Option (PanelTree × List String)
  | 0,_ => none
  | _,[] => none
  | k+1,t::ts => do
    if t.startsWith "!" then return (.leaf (←readDirectRow (t.drop 1)),ts)
    let j ← t.toNat?
    if h : j<4 then
      let (left,rest) ← readPanelTree k ts
      let (right,ending) ← readPanelTree k rest
      return (.split ⟨j,h⟩ left right,ending)
    else none

def readPanelRoot (s : String) : Option (OuterRecord × PanelTree) := do
  match s.splitOn "@" with
  | [region,data] =>
    let b ← readDirectBox (←(region.splitOn ",").mapM readQuotient)
    let (tree,rest) ← readPanelTree 3 (data.splitOn "#")
    if rest.isEmpty then return (b,tree) else none
  | _ => none

def readPanelForest (s : String) := (s.splitOn "|").mapM readPanelRoot
def splitTableCheck (s : String) (size : ℕ) : Bool :=
  match readPanelForest s with
  | some rows => decide (rows.length=size) && rows.all (fun r=>r.2.check r.1)
  | none => false

theorem decoded_split_table {s : String} {size : ℕ} (h : splitTableCheck s size=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :
    ∃ rows,readPanelForest s=some rows ∧ rows.length=size ∧
      ∀ r∈rows,JointBox (T:ℝ) r.1.box := by
  cases eq : readPanelForest s with
  | none => simp [splitTableCheck,eq] at h
  | some rows =>
    obtain ⟨length,correct⟩ : rows.length=size ∧ rows.all (fun r=>r.2.check r.1)=true := by
      simpa [splitTableCheck,eq] using h
    exact ⟨rows,rfl,length,fun r member=>split_panel_terminal r.2 r.1 (List.all_eq_true.mp correct r member) lo hi⟩
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.decoded_split_table
