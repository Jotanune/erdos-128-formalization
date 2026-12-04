import Main_ForestGridBlocks
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def recordGrid (r : JointRecord) (absolute : Bool) :=
  if absolute then r.absolute else r.residual

def recordCell (r : JointRecord) (absolute : Bool) : ℚ → Slab → Bool :=
  let b:=r.region
  let w:=if absolute then r.right else r.left
  let o:=if absolute then ForestObservable.absolute else .residual
  let j:=r.energy.base.J
  let h:=r.energy.base.bias
  let d:=domainTop (baseBox b)
  frozenCell b w o j h r.fixed (freezePiece .low b w o j h r.fixed 0 d)
    (freezePiece .high b w o j h r.fixed 0 d)

def gridPart (r : JointRecord) (absolute : Bool) (width cuts idx : ℕ) : Bool :=
  let marked:=markedIntervals 0 (recordGrid r absolute)
  ((portions width cuts marked)[idx]?).any (fun chunk=>chunk.all (fun q=>recordCell r absolute q.1 q.2))

def endsAtTop (r : JointRecord) (absolute : Bool) : Bool :=
  (recordGrid r absolute).any (fun g=>decide (domainTop (baseBox r.region) ≤ g.endAt))

def basePart (strong : Bool) (r : JointRecord) : Bool :=
  (if strong then Correlated.energyDomain r else legacyEnergy r) &&
  decide (3/8≤r.region.xl ∧ 0<(baseBox r.region 4).lo ∧ 0<(baseBox r.region 12).lo) &&
  endsAtTop r false && endsAtTop r true

theorem grid_of_parts (r : JointRecord) (absolute : Bool) (w k : ℕ)
    (regular : 3/8≤r.region.xl ∧ 0<(baseBox r.region 4).lo ∧ 0<(baseBox r.region 12).lo)
    (endpoint : endsAtTop r absolute=true) (pass : ∀ j : Fin (k+1),gridPart r absolute w k j=true) :
    frozenGrid r.region (if absolute then r.right else r.left)
      (if absolute then .absolute else .residual) r.energy.base.J r.energy.base.bias r.fixed
      (recordGrid r absolute)=true := by
  obtain ⟨g,member,ge⟩:=List.any_eq_true.mp endpoint
  have reached : ∃ q∈recordGrid r absolute,domainTop (baseBox r.region)≤q.endAt :=
    ⟨g,member,of_decide_eq_true ge⟩
  have good:=pass_all_portions (fun q : ℚ×Slab => recordCell r absolute q.1 q.2)
    (markedIntervals 0 (recordGrid r absolute)) w k pass
  have walk:=walk_from_marked (recordCell r absolute) _ 0 _ reached good
  unfold frozenGrid
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true regular,walk⟩

def oneRow (test : JointRecord→Bool) (s : String) : Bool :=
  match readJoints s with
  | some [r]=>test r
  | _=>false

theorem assembled_frozen_table (strong : Bool) (s : String) (w k v h : ℕ)
    (base : oneRow (basePart strong) s=true)
    (left : ∀  j : Fin (k+1),oneRow (fun r=>gridPart r false w k j) s=true)
    (right : ∀  j : Fin (h+1),oneRow (fun r=>gridPart r true v h j) s=true) :
    frozenTable strong s 1=true := by
  cases a : readJoints s with
  | none=>simp [oneRow,a] at base
  | some rows =>
    cases rows with
    | nil=>simp [oneRow,a] at base
    | cons r rs=>
      cases rs with
      | cons r' rs' =>simp [oneRow,a] at base
      | nil=>
        simp only [oneRow,a,basePart,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at base
        obtain ⟨energy,xbound,hlow,ylow,endLeft,endRight⟩ := base
        have reg := And.intro xbound (And.intro hlow ylow)
        have l:=grid_of_parts r false w k reg endLeft (fun j=>by simpa only [oneRow,a] using left j)
        have u:=grid_of_parts r true v h reg endRight (fun j=>by simpa only [oneRow,a] using right j)
        simp only [recordGrid,Bool.false_eq_true,if_false,if_true] at l u
        simp [frozenTable,a,frozenRow,energy,l,u]
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.grid_of_parts
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.assembled_frozen_table
