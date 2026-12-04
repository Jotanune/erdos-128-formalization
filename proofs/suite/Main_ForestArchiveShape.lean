import Main_ForestNumericBridge
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.Archive
open Forest

inductive Shape where
  | leaf (event : ℕ) (tag : Char)
  | split (axis : Fin 4) (lower upper : Shape)

def Shape.count : Shape → ℕ
  | .leaf _ _ => 1
  | .split _ l r => l.count + r.count

/-- The input lists events in reverse archival order. In forward order the
upper child and upper root precede the lower child and lower root. -/
def readStep (state : Option (List Shape × ℕ)) (code : Char) : Option (List Shape × ℕ) := do
  let (stack, index + 1) ← state | none
  let k := code.toNat - '0'.toNat
  if code < '0' then none
  else if h : k < 4 then
    let upper :: lower :: rest := stack | none
    return (.split ⟨k,h⟩ lower upper :: rest,index)
  else if 'a' ≤ code ∧ code ≤ 'o' then return (.leaf (index+1) code :: stack,index)
  else none

def readForest (tape : String) : Option (Shape × Shape) := do
  let chars := tape.toList
  let ([upper,lower],0) ← chars.foldl readStep (some ([],chars.length)) | none
  return (lower,upper)

def midpoint (b : Box) (j : Fin 4) := (b.lower j+b.upper j)/2

def Shape.partition : Shape → Box → Partition ℕ
  | .leaf i _, _ => .leaf i
  | .split j l r, b =>
    let q := midpoint b j
    .split j q (l.partition (leftBox b j q)) (r.partition (rightBox b j q))

def rootVolume (b : Box) : ℚ := (b.upper 0-b.lower 0)*(b.upper 1-b.lower 1)*
  (b.upper 2-b.lower 2)*(b.upper 3-b.lower 3)

theorem volume_partition (b : Box) (j : Fin 4) :
    rootVolume (leftBox b j (midpoint b j)) + rootVolume (rightBox b j (midpoint b j)) = rootVolume b := by
  fin_cases j <;> simp (config := {decide := true}) [rootVolume,leftBox,rightBox,Function.update,midpoint] <;> ring

def Shape.volume : Shape → Box → ℚ
  | .leaf _ _, b => rootVolume b
  | .split j l r, b =>
    let q := midpoint b j
    l.volume (leftBox b j q) + r.volume (rightBox b j q)

theorem volume_all_leaves (t : Shape) (b : Box) : t.volume b = rootVolume b := by
  induction t generalizing b with
  | leaf => rfl
  | split j l r hl hr => simpa only [Shape.volume,hl,hr] using volume_partition b j

theorem two_root_volumes (l r : Shape) :
    l.volume (forestRoot false)=1/9400 ∧ r.volume (forestRoot true)=51/235000 ∧
    l.volume (forestRoot false) + r.volume (forestRoot true)=19/58750 := by
  rw [volume_all_leaves,volume_all_leaves]
  simp (config := {decide := true}) [rootVolume,forestRoot,coord4]
  norm_num

def census (s : String) (l r : ℕ) : Bool :=
  match readForest s with
  | some (a,b) => decide (a.count=l ∧ b.count=r)
  | none => false

theorem read_census {s : String} {l r : ℕ} (h : census s l r=true) :
    ∃ a b, readForest s=some (a,b) ∧ a.count=l ∧ b.count=r := by
  cases eq : readForest s with
  | none => simp [census,eq] at h
  | some p =>
    exact ⟨p.1,p.2,rfl,by simpa only [census,eq,decide_eq_true_eq] using h⟩

end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.volume_partition
#print axioms SparseHalfSuite.Cuts.Archive.volume_all_leaves
#print axioms SparseHalfSuite.Cuts.Archive.two_root_volumes
#print axioms SparseHalfSuite.Cuts.Archive.read_census
