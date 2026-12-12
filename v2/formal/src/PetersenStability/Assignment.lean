import PetersenStability.Neighbours

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


structure Plan (G : SimpleGraph V) (w : V → ℝ) extends Seed G w where
  tf : TriangleFree G
  hw : Normalized w

theorem degree_pair_cap (tf : TriangleFree G) (h : ∀u,0≤X u) {u v : V} (e : G.Adj u v) :
    weightedDegree G X u+weightedDegree G X v≤load X := by
  unfold weightedDegree load
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases a : G.Adj u i
  · have b : ¬G.Adj v i:=fun hi=>tf u v i e hi a.symm
    simp [a,b]
  by_cases b : G.Adj v i <;> simp [a,b,h i]

namespace Plan

variable (p : Plan G w)


def field (a : Name) := {u|lossRow G p.U a u≤1/25}
def bad : Set V := {u|∀a,u∉p.field a}
def residual := restricted w p.bad
def keep (a : Name) := restricted (p.U a) (p.field a)
def team (a : Name) := restricted w (p.field a)

theorem product_bound {a b : Name} (adj : P.Adj a b) (v : V) :
    weightedDegree G (p.U a) v*weightedDegree G (p.U b) v ≤ 1/100000000 := by
  have E:=cut_product p.tf (p.nn a) (p.nn b) v
  have L (j : Name) : 0≤∑k,debit G p.U j k :=
    sum_nonneg fun k _=>debit_nn G p.nn j k
  have B : (∑k,debit G p.U a k)+(∑k,debit G p.U b k)≤debt G p.U := by
    have H : (∑i∈({a,b}:Finset Name),∑k,debit G p.U i k)≤(∑i,∑k,debit G p.U i k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>L i)
    rw [sum_pair adj.ne] at H
    exact H
  have A (a b : Name) : debit G p.U a b≤∑k,debit G p.U a k :=
    single_le_sum (s:=univ) (f:=debit G p.U a) (fun k _=>debit_nn G p.nn a k) (mem_univ b)
  have D : debit G p.U a b=vacancy G (p.U a) (p.U b) := if_pos adj
  linarith only [A a b,A b a,debit_rev G p.U a b,B,p.miss,D,E]

theorem field_bound {a j : Name} {u : V} (hu : u∈p.field a) (ha : P.Adj a j) :
    load (p.U j)-1/25 ≤ weightedDegree G (p.U j) u := by
  change lossRow G p.U a u ≤ 1/25 at hu
  linarith only [loss_part G p.nn ha u,hu]

theorem old_min (a : Name) : 9999/100000≤ load (p.U a) :=
  by linarith only [(abs_le.mp (p.size a)).1]

theorem old_max (a : Name) : load (p.U a) ≤10001/100000 :=
  by linarith only [(abs_le.mp (p.size a)).2]

theorem disjoint {a b : Name} {u : V} (hu : u∈p.field a) (hv : u∈p.field b) : a=b := by
  by_contra ne
  obtain ⟨j,k,hj,hk,h⟩:=neighbours.2.2 a b ne
  have ej : 1/20≤weightedDegree G (p.U j) u := by
    linarith only [p.field_bound hu hj,p.old_min j]
  have ek : 1/20≤weightedDegree G (p.U k) u := by
    linarith only [p.field_bound hv hk,p.old_min k]
  linarith only [mul_le_mul ej ek (by norm_num) (deg_nn G (p.nn j) u),p.product_bound h u]

theorem only_edges {a b : Name} {u v : V} (hu : u∈p.field a) (hv : v∈p.field b)
    (e : G.Adj u v) : P.Adj a b := by
  by_contra ne
  obtain ⟨j,hj,hk⟩:=neighbours.2.1 a b ne
  linarith only [p.field_bound hu hj,p.field_bound hv hk,p.old_min j,
    degree_pair_cap p.tf (p.nn j) e]

theorem unassigned {u : V} (hu : u∉p.bad) : ∃a,u∈p.field a := by
  by_contra! h
  exact hu h

theorem one {u : V} {a : Name} (hu : u∈p.field a) (f : Family V) :
    (∑k,restricted (f k) (p.field k) u)=f a u := by
  rw [sum_eq_single a]
  · exact if_pos hu
  · intro j _ ne
    exact if_neg (show u∉p.field j from fun h=>ne (p.disjoint h hu))
  · simp

theorem partition (u : V) : cover p.team u+p.residual u=w u := by
  by_cases h : u∈p.bad
  · have K : cover p.team u=0 := sum_eq_zero fun a _=>if_neg (h a)
    rw [K,zero_add]
    exact if_pos h
  obtain ⟨a,ha⟩:=p.unassigned h
  have K : cover p.team u=w u := p.one ha (fun _=>w)
  rw [K,show p.residual u=0 from if_neg h,add_zero]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.product_bound
#print axioms L128.PetersenStability.Plan.disjoint
#print axioms L128.PetersenStability.Plan.only_edges
#print axioms L128.PetersenStability.Plan.partition

