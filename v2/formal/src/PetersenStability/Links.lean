import PetersenStability.Majority

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def edgeSum (f : Name → Name → ℝ) := ∑a,∑b∈N a,f a b
theorem edge_le {f g : Name → Name → ℝ} (h : ∀a b,P.Adj a b→f a b≤g a b) :
    edgeSum f ≤ edgeSum g := sum_le_sum fun a _=>sum_le_sum fun b hb=>h a b (mem_N.mp hb)

theorem edge_sum (f : Name → Name → ℝ) :
    edgeSum f=∑a,∑b,if P.Adj a b then f a b else 0 := by
  simp only [edgeSum,N,sum_filter]

theorem edge_flip (f : Name → Name → ℝ) : edgeSum f=edgeSum (fun a b=>f b a) := by
  rw [edge_sum,edge_sum,sum_comm]
  exact sum_congr rfl fun a _=>sum_congr rfl fun b _=>by simp only [P.adj_comm]

theorem edge_add (f g : Name → Name → ℝ) :
    edgeSum (fun a b=>f a b+g a b)=edgeSum f+edgeSum g := by
  simp only [edgeSum,sum_add_distrib]

theorem edge_sub (f g : Name → Name → ℝ) :
    edgeSum (fun a b=>f a b-g a b)=edgeSum f-edgeSum g := by
  simp only [edgeSum,sum_sub_distrib]

theorem edge_scale (q : ℝ) (f : Name → Name → ℝ) :
    edgeSum (fun a b=>q*f a b)=q*edgeSum f := by simp only [edgeSum,mul_sum]

theorem sum_interact {ι : Type*} [Fintype ι] (G : SimpleGraph V) (f : ι → V → ℝ)
    (g : V → ℝ) :
    ∑i,interaction G (f i) g=interaction G (fun u=>∑i,f i u) g := by
  simp only [←Near.mean]
  exact sum_aggr f _

theorem sum_interact_right {ι : Type*} [Fintype ι] (G : SimpleGraph V) (f : V → ℝ)
    (g : ι → V → ℝ) :
    ∑i,interaction G f (g i)=interaction G f (fun u=>∑i,g i u) := by
  simp only [interaction_eq_degree_sum]
  exact sum_aggr g _

theorem sum_interact_both (G : SimpleGraph V) (U W : Family V) :
    ∑a,∑b,interaction G (U a) (W b)=interaction G (cover U) (cover W) := by
  simp only [sum_interact_right,sum_interact]
  rfl

theorem links_cap (G : SimpleGraph V) (U : Family V) (h : ∀a v,0≤U a v)
    (g : ∀v,cover U v≤X v) :
    edgeSum (fun a b=>interaction G (U a) (U b))≤2*energy G X := by
  have E : edgeSum (fun a b=>interaction G (U a) (U b)) ≤
      ∑a,∑b,interaction G (U a) (U b) := by
    exact sum_le_sum fun a _=>sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun b _ _=>interaction_nn G (h a) (h b))
  rw [sum_interact_both] at E
  rw [←ordered_self,Near.mean]
  exact E.trans (interaction_incr G (cover_nn h) (cover_nn h) g g)

theorem added (G : SimpleGraph V) (A B C : V → ℝ) :
    interaction G (fun v=>A v+B v) C=interaction G A C+interaction G B C := by
  simp only [←Near.mean,av_add_left]

theorem added' (G : SimpleGraph V) (A B C : V → ℝ) :
    interaction G A (fun v=>B v+C v)=interaction G A B+interaction G A C := by
  rw [interaction_symm,added,interaction_symm G B,interaction_symm G C]

theorem joined (G : SimpleGraph V) (A B C : V → ℝ) :
    vacancy G (fun v=>A v+B v) C=vacancy G A C+vacancy G B C := by
  simp only [vacancy,load_add,added]
  ring

theorem split_at (X : V → ℝ) (S : Set V) :
    (fun u=>restricted X S u+restricted X Sᶜ u)=X := by
  funext u
  by_cases h : u∈S <;> simp [restricted,h]

theorem vacancy_same (G : SimpleGraph V) (hx : ∀u,0≤X u) (hy : ∀u,0≤Y u) (S : Set V) :
    vacancy G (restricted X S) (restricted Y S)+vacancy G (restricted X Sᶜ) (restricted Y Sᶜ)
    ≤vacancy G X Y := by
  have H (s : Set V) := vacancy_incr G (set_nn hx s) (set_nn hy s) (fun u=>le_refl _)
    (set_le hy s)
  apply le_trans (add_le_add (H S) (H Sᶜ))
  rw [←joined,split_at]


end
end L128.PetersenStability
#print axioms L128.PetersenStability.edge_flip
#print axioms L128.PetersenStability.links_cap
#print axioms L128.PetersenStability.vacancy_same

