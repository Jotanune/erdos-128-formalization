import PetersenStability.Tone

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem degree_add (G : SimpleGraph V) (f g : V → ℝ) (u : V) :
    weightedDegree G (fun v=>f v+g v) u=weightedDegree G f u+weightedDegree G g u := by
  unfold weightedDegree
  rw [←sum_add_distrib]
  exact sum_congr rfl fun v _=>by split_ifs <;> simp

theorem degree_compare (G : SimpleGraph V) (h : ∀u,X u≤Y u) (v : V) :
    weightedDegree G X v≤weightedDegree G Y v ∧
      weightedDegree G Y v-weightedDegree G X v≤load Y-load X := by
  let f u:=Y u-X u
  have E : weightedDegree G Y v-weightedDegree G X v=weightedDegree G f v := by
    unfold weightedDegree
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun u _=>by unfold f; split_ifs <;> ring
  have hn : ∀u,0≤f u:=fun u=>sub_nonneg.mpr (h u)
  rw [←sub_nonneg,E,←load_sub]
  exact ⟨deg_nn G hn v,deg_mass G hn v⟩

theorem degree_sum {ι : Type*} [Fintype ι] (G : SimpleGraph V) (f : ι → V → ℝ) (u : V) :
    weightedDegree G (fun v=>∑a,f a v) u=∑a,weightedDegree G (f a) u := by
  simp only [←hit_mass]
  exact (sum_aggr f _).symm

theorem cross_eq (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (u : V) :
    crossDegree G w S u=weightedDegree G (restricted w S) u := by
  refine sum_congr rfl ?_
  intro v _
  by_cases h : v∈S <;> by_cases q : G.Adj u v <;> simp [restricted,h,q]

namespace Plan

variable (p : Plan G w)


theorem lost_contact (a : Name) (v : V) :
    weightedDegree G (p.U a) v-weightedDegree G (p.team a) v≤1/2000000 := by
  linarith only [p.fall a,(degree_compare G (p.keep_old a) v).2,(degree_compare G (p.keep_new a) v).1]

theorem gained_contact (a : Name) (v : V) :
    weightedDegree G (p.team a) v-weightedDegree G (p.U a) v≤1/2000000 := by
  linarith only [p.rise a,(degree_compare G (p.keep_new a) v).2,(degree_compare G (p.keep_old a) v).1]

theorem min_contact {a j : Name} {u : V} (hu : u∈p.field a) (hj : j∈N a) :
    59/1000≤weightedDegree G (p.team j) u := by
  linarith only [p.old_min j,p.field_bound hu (mem_N.mp hj),p.lost_contact j u]

theorem no_contact {a j : Name} {u : V} (hu : u∈p.field a) (hj : j∉N a) :
    weightedDegree G (p.team j) u=0 := by
  apply sum_eq_zero
  intro v _
  by_cases h : G.Adj u v
  · have no : v∉p.field j:=fun hv=>hj (mem_N.mpr (p.only_edges hu hv h))
    simp [team,restricted,no,h]
  simp [h]

theorem tint_degree {a : Name} {u : V} (hu : u∈p.field a) (S : Set V) :
    crossDegree G w S u= (∑j∈N a,weightedDegree G (p.tinted S j) u)+
      weightedDegree G (restricted p.residual S) u := by
  have E : restricted w S=(fun v=> (∑j,p.tinted S j v)+restricted p.residual S v) := by
    funext v
    by_cases h : v∈S
    · simpa only [cover,tinted,restricted,if_pos h] using (p.partition v).symm
    simp [tinted,restricted,h]
  rw [cross_eq,E,degree_add,degree_sum]
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  apply le_antisymm _ (deg_nn G (set_nn (p.team_nn j) S) u)
  exact (degree_compare G (set_le (p.team_nn j) S) u).1.trans_eq (p.no_contact hu hj)

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.degree_compare
#print axioms L128.PetersenStability.Plan.lost_contact
#print axioms L128.PetersenStability.Plan.gained_contact
#print axioms L128.PetersenStability.Plan.tint_degree

