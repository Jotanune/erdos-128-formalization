import Main_WindowControlsGroup13
import R4_RepairedBarrier

namespace SparseHalfSuite.CriticalControls
open SpectralReplay R3Window BigOperators

def fixedGraph := R3WindowData.row13.1
def changedGraph := R4Repaired.data.graph
def fixedFree : Array ℚ := #[(1/18),(1/18),(1/18),(1/18),0,0,0,(1/18),0,0,(1/18),0,0,0,(1/18),0,(1/18),(1/18)]
def changedFree : Array ℚ := #[0,0,(31/574),0,(29/574),0,0,(16/287),0,(16/287),0,(33/574),0,(16/287),(17/287),0,(16/287),(16/287)]

def correctedComponents (g : Graph) (S B : List Nat) (median : ℚ) : ℚ × ℚ × ℚ :=
  let w := weight g
  let cap : RV g := fun i => if S.contains i.val then 0 else w i
  let bvec : RV g := fun i => if B.contains i.val then w i else 0
  let s := 1-mass cap
  let k := s/(2*mass bvec)
  let degree (i : vertex g) := ∑ j, adjacencyQ g i j*cap j
  let spread := mass fun i => cap i*|degree i-median|
  let base := (49/2000)*(1-s)^2+k^2*bill g bvec
  let cross := k*rationalForm g bvec cap
  (base+cross,base+cross/2+spread/4,spread/2)

theorem same_edges_different_weights :
    fixedGraph.rows=changedGraph.rows ∧ fixedGraph.units≠changedGraph.units ∧
    2*bill fixedGraph (weight fixedGraph)=8/27 ∧ 2*bill changedGraph (weight changedGraph)=1191/4018 := by decide +kernel

theorem distinct_budgets :
    correctedComponents fixedGraph [1,4,5,6,7,8,10,13,16,17] [7,8,10,13,16,17] (1/6)=
      (12389/364500,8639/364500,0) ∧
    correctedComponents changedGraph [5,6,16,17] [16,17] (78/287)=
      (4484721/164738000,4306971/164738000,3385/329476) := by decide +kernel

theorem fixed_physical :
    beta (adjacency fixedGraph) (caps fixedGraph) ≤ (5/324:ℝ) ∧
    bill fixedGraph (actual fixedGraph control13.allocation)=16/729 := by
  have p := physical (g:=fixedGraph) (f:=actual fixedGraph fixedFree) (q:=5/324) (by decide +kernel)
  exact ⟨by simpa using p.2.2,by decide +kernel⟩

theorem changed_physical :
    beta (adjacency changedGraph) (caps changedGraph) ≤ (1224/82369:ℝ) ∧
    bill changedGraph (actual changedGraph changedFree)=1224/82369 ∧
    3/125 < (4306971/164738000:ℚ) := by
  have p := physical (g:=changedGraph) (f:=actual changedGraph changedFree) (q:=1224/82369) (by decide +kernel)
  exact ⟨by simpa using p.2.2,by decide +kernel⟩

#print axioms SparseHalfSuite.CriticalControls.same_edges_different_weights
#print axioms SparseHalfSuite.CriticalControls.distinct_budgets
#print axioms SparseHalfSuite.CriticalControls.fixed_physical
#print axioms SparseHalfSuite.CriticalControls.changed_physical
end SparseHalfSuite.CriticalControls
