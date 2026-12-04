import Inertia_PivotBounds
import Rigidity_ThreeBlocks
open Finset
namespace SparseHalfSuite.PivotCensus
noncomputable section

def grid (D : Array (Array Int)) (r : Rows) := #[D[r.a]!,D[r.b]!,D[r.c]!,D[r.d]!,D[r.e]!]
def totalBits (W : Array Nat) (r : Rows) := W[r.a]!+W[r.b]!+W[r.c]!+W[r.d]!+W[r.e]!
def corr (D : Array (Array Int)) (r : Rows) (k j : ℕ) : ℤ :=
  let v := grid D r
  ((v[(k+2)%5]!)[j]!+(v[(k+4)%5]!)[j]!)-((v[(k+1)%5]!)[j]!+(v[(k+3)%5]!)[j]!)
def best (r : Rows) (k : ℕ) := indices.foldl (fun u j=>max u (corr dots r k j).natAbs) 0
def bill (r : Rows) (k : ℕ) := totalBits sizes r-best r k
def encode (m : Fin 5→Fin 32) : Rows := ⟨m 0,m 1,m 2,m 3,m 4⟩
def entry (m : Fin 5→Fin 32) (s t : Fin 5) : ℤ := if (m s).val.testBit t.val then 1 else 0
def dir (p s : Fin 5) : ℤ := direction p.val s.val

theorem table_bills (r : Rows) :
    table dots sizes r=((indices.map (bill r)).sum,(indices.map (bill r)).foldl max 0) := rfl

theorem row_data : (∀ (m : Fin 32) (t : Fin 5),(dots[m.val]!)[t.val]! =
    ∑ i : Fin 5,(if m.val.testBit i.val then (1:ℤ) else 0)*dir t i) ∧
    ∀ m : Fin 32,(sizes[m.val]!:ℤ)=∑ i : Fin 5,(if m.val.testBit i.val then (1:ℤ) else 0) := by decide

theorem grid_at (m : Fin 5→Fin 32) (i j : Fin 5) :
    ((grid dots (encode m))[i.val]!)[j.val]! =∑ t,entry m i t*dir j t := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with eq|eq|eq|eq|eq <;> subst i <;> exact row_data.1 _ _

theorem direction_rules : (∀ i j : Fin 5,dir i j=0 ∨ dir i j=1 ∨ dir i j= -1) ∧
    (∀ i : Fin 5,(∑ j,dir i j)=0) ∧
    (∀ i : Fin 5,(∑ j,(1+dir i j)*(1+dir i (j+1)))=2 ∧
      (∑ j,(1-dir i j)*(1-dir i (j+1)))=2) := by decide

theorem phase_sum (y : Fin 5→ℤ) (k : Fin 5) :
    (∑ i,dir k i*y i)=(y (k+2)+y (k+4))-(y (k+1)+y (k+3)) := by
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with eq|eq|eq|eq|eq <;> subst k
  all_goals simp (config := {decide := true}) [dir,direction];ring

theorem corr_physical (m : Fin 5→Fin 32) (k j : Fin 5) :
    corr dots (encode m) k.val j.val=∑ s,∑ t,dir k s*(entry m s t*dir j t) := by
  let g s := ∑ t,entry m s t*dir j t
  have e (i : Fin 5) := grid_at m (k+i) j
  have a : ((grid dots (encode m))[(k.val+2)%5]!)[j.val]! =g (k+2) := e 2
  have b : ((grid dots (encode m))[(k.val+4)%5]!)[j.val]! =g (k+4) := e 4
  have c : ((grid dots (encode m))[(k.val+1)%5]!)[j.val]! =g (k+1) := e 1
  have d : ((grid dots (encode m))[(k.val+3)%5]!)[j.val]! =g (k+3) := e 3
  simp only [←mul_sum]
  change _=∑ s,dir k s*g s
  rw [phase_sum];exact congrArg₂ (·-·) (congrArg₂ (·+·) a b) (congrArg₂ (·+·) c d)

theorem mass_physical (m : Fin 5→Fin 32) :
    ((totalBits sizes (encode m):ℕ):ℤ)=∑ s,∑ t,entry m s t := by
  let g s := ∑ t,entry m s t
  change (((sizes[(m 0).val]!+sizes[(m 1).val]!+sizes[(m 2).val]!+sizes[(m 3).val]!+sizes[(m 4).val]!:ℕ):ℤ))=∑ s,g s
  push_cast
  have value s : (sizes[(m s).val]!:ℤ)=g s := row_data.2 _
  simp only [value,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change g 0+g 1+g 2+g 3+g 4=g 0+(g 1+(g 2+(g 3+g 4)))
  ring

end
end SparseHalfSuite.PivotCensus
#print axioms SparseHalfSuite.PivotCensus.table_bills
#print axioms SparseHalfSuite.PivotCensus.row_data
#print axioms SparseHalfSuite.PivotCensus.grid_at
#print axioms SparseHalfSuite.PivotCensus.direction_rules
#print axioms SparseHalfSuite.PivotCensus.phase_sum
#print axioms SparseHalfSuite.PivotCensus.corr_physical
#print axioms SparseHalfSuite.PivotCensus.mass_physical
