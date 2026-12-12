import ArcSorting
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

variable {I : Type}

def adjacent (φ : I→Fin (3*k-1)) (i j : I) := Crown.cyclic k (φ i).val (φ j).val=true
instance (φ : I→Fin (3*k-1)) : DecidableRel (adjacent φ) :=
  fun i j=>by unfold adjacent;infer_instance

theorem edges_commute (φ : I→Fin (3*k-1)) : Symmetric (adjacent φ) := by
  intro i j
  simp only [adjacent,Crown.cyclic,decide_eq_true_eq]
  exact Or.symm

theorem no_self (φ : I→Fin (3*k-1)) : Irreflexive (adjacent φ):=by
  intro i
  simp only [adjacent,Crown.cyclic,decide_eq_true_eq]
  omega

theorem no_triangle (φ : I→Fin (3*k-1)) : TriangleFree (adjacent φ):=by
  intro i j l a b c
  simp only [adjacent,Crown.cyclic,decide_eq_true_eq] at a b c
  have x:=(φ i).isLt
  have y:=(φ j).isLt
  have z:=(φ l).isLt
  omega

def adjacency (φ : I→Fin (3*k-1)):=matrixOf (adjacent φ)

theorem graph_eq (φ : I→Fin (3*k-1)) (i j : I) :
    adjacency φ i j=Crown.andMatrix k (φ i) (φ j):=rfl

theorem symmetric (φ : I→Fin (3*k-1)) : symm (adjacency φ):=by
  intro i j
  unfold adjacency matrixOf
  exact if_congr ⟨fun h=>edges_commute φ h,fun h=>edges_commute φ h⟩ rfl rfl

theorem diagonal (φ : I→Fin (3*k-1)) (i : I) : adjacency φ i i=0:=by
  exact if_neg (no_self φ i)

theorem nonnegative (φ : I→Fin (3*k-1)) (i j : I) : 0≤adjacency φ i j:=by
  unfold adjacency matrixOf
  split <;> norm_num

variable [Fintype I] [DecidableEq I] [Nonempty I]

theorem strict_degree (φ : I→Fin (3*k-1))
    (bad : 1/50<beta (adjacency φ) (uniform I)) (i : I) :
    (∑ j,adjacency φ i j)<(Fintype.card I:ℝ)*(2/5):=by
  let T:=univ.filter (adjacent φ i)
  have st : Independent (adjacent φ) T:=by
    intro x hx y hy d
    exact no_triangle φ i x y (mem_filter.mp hx).2 d (edges_commute φ (mem_filter.mp hy).2)
  have a:=independence_lt (adjacent φ) (edges_commute φ) (no_self φ) (no_triangle φ)
    uniform_capacity bad (real_completion Completion.discrete_completion_proved) T st
  have eq : value (uniform I) T=(∑ j,adjacency φ i j)/(Fintype.card I:ℝ):=by
    unfold value T
    rw [sum_filter,sum_div]
    apply sum_congr rfl
    intro j _
    by_cases e : adjacent φ i j <;> simp [uniform,adjacency,matrixOf,orderR,e]
  rw [eq] at a
  exact (div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card I)).mp a
    |>.trans_eq (mul_comm _ _)

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.edges_commute
#print axioms SparseHalfSuite.Graphon.Third.Arc.no_self
#print axioms SparseHalfSuite.Graphon.Third.Arc.no_triangle
#print axioms SparseHalfSuite.Graphon.Third.Arc.graph_eq
#print axioms SparseHalfSuite.Graphon.Third.Arc.symmetric
#print axioms SparseHalfSuite.Graphon.Third.Arc.diagonal
#print axioms SparseHalfSuite.Graphon.Third.Arc.nonnegative
#print axioms SparseHalfSuite.Graphon.Third.Arc.strict_degree
