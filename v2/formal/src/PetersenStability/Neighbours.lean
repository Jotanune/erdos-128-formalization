import PetersenStability.Monotone

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev P : SimpleGraph Name := petersen
def N (a : Name) : Finset Name := univ.filter (P.Adj a)

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

theorem neighbours : (∀a,(N a).card=3) ∧
    (∀a b,¬P.Adj a b → ∃j,P.Adj a j ∧ P.Adj b j) ∧
    (∀a b,a≠b → ∃j k,P.Adj a j ∧ P.Adj b k ∧ P.Adj j k) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem mem_N {a b : Name} : b∈N a ↔ P.Adj a b := by simp [N]

def lossRow (G : SimpleGraph V) (U : Family V) (a : Name) (v : V) :=
  ∑j∈N a,(load (U j)-weightedDegree G (U j) v)

theorem deg_mass (G : SimpleGraph V) (h : ∀u,0≤X u) (v : V) : weightedDegree G X v≤load X :=
  (degree_range G h rfl v).2

theorem loss_nonneg (G : SimpleGraph V) {U : Family V} (hn : ∀a v,0≤U a v) (a : Name)
    (v : V) : 0≤lossRow G U a v :=
  sum_nonneg fun j _=>sub_nonneg.mpr (deg_mass G (hn j) v)

theorem loss_part (G : SimpleGraph V) {U : Family V} (hn : ∀a v,0≤U a v)
    {a b : Name} (adj : P.Adj a b) (v : V) :
    load (U b)-weightedDegree G (U b) v ≤ lossRow G U a v :=
  single_le_sum (s:=N a) (f:=fun j=>load (U j)-weightedDegree G (U j) v)
    (fun j _=>sub_nonneg.mpr (deg_mass G (hn j) v)) (mem_N.mpr adj)

theorem debit_row (G : SimpleGraph V) (U : Family V) (a : Name) :
    (∑j,debit G U a j)=av (U a) (lossRow G U a) := by
  unfold debit lossRow N
  rw [←sum_filter]
  rw [av_sum (U a) _ (fun j v=>load (U j)-weightedDegree G (U j) v)]
  exact sum_congr rfl fun j _=>vacancy_row _ _ _

theorem debt_rows (G : SimpleGraph V) (U : Family V) :
    debt G U=∑a,av (U a) (lossRow G U a) := sum_congr rfl fun a _=>debit_row G U a


end
end L128.PetersenStability
#print axioms L128.PetersenStability.neighbours
#print axioms L128.PetersenStability.debit_row
#print axioms L128.PetersenStability.debt_rows

