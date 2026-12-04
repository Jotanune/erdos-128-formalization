import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace HybridFiniteLift
open scoped BigOperators

/-- A sample is an arbitrary function on the finite set of positions. -/
noncomputable def sampleWeight {I V : Type*} [Fintype I] (w : V → ℝ) (x : I → V) : ℝ :=
  ∏ i, w (x i)

theorem sampleWeight_nonneg {I V : Type*} [Fintype I] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (x : I → V) : 0 ≤ sampleWeight w x :=
by
  classical
  have aux (s : Finset I) : 0 ≤ s.prod (fun i => w (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha]; exact mul_nonneg (hw _) ih
  exact aux Finset.univ

theorem sampleWeight_sum {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (w : V → ℝ) (hw : ∑ v, w v = 1) : ∑ x : I → V, sampleWeight w x = 1 := by
  classical
  calc
    _ = ∏ _i : I, ∑ v, w v := (Fintype.prod_sum (fun (_ : I) (v : V) => w v)).symm
    _ = 1 := by simp [hw]

def reorder {I V : Type*} (p : Equiv.Perm I) : (I → V) ≃ (I → V) where
  toFun x := fun i => x (p i)
  invFun x := fun i => x (p.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem sampleWeight_reorder {I V : Type*} [Fintype I]
    (w : V → ℝ) (p : Equiv.Perm I) (x : I → V) :
    sampleWeight w (reorder p x) = sampleWeight w x :=
  Equiv.prod_comp p (fun i => w (x i))

theorem iid_exchange {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (w : V → ℝ) (p : Equiv.Perm I) (f : (I → V) → ℝ) :
    ∑ x, sampleWeight w x * f (reorder p x) = ∑ x, sampleWeight w x * f x := by
  classical
  calc
    _ = ∑ x, sampleWeight w (reorder p x) * f (reorder p x) := by
      simp only [sampleWeight_reorder]
    _ = _ := Equiv.sum_comp (reorder p) (fun x => sampleWeight w x * f x)

/-- A finite graph can be pulled back along any map, including a non-injective one. -/
structure TFGraph (V : Type*) where
  edge : V → V → Bool
  symm : ∀ u v, edge u v = edge v u
  loopless : ∀ u, edge u u = false
  noTriangle : ∀ u v z, edge u v = true → edge v z = true → edge z u = false

def induced {I V : Type*} (G : TFGraph V) (x : I → V) : TFGraph I where
  edge i j := G.edge (x i) (x j)
  symm i j := G.symm (x i) (x j)
  loopless i := G.loopless (x i)
  noTriangle i j k := G.noTriangle (x i) (x j) (x k)

theorem collision_nonedge {I V : Type*} (G : TFGraph V) (x : I → V) {i j : I}
    (h : x i = x j) : (induced G x).edge i j = false := by
  change G.edge (x i) (x j) = false
  rw [h, G.loopless]

theorem induced_composition {I V : Type*} (G : TFGraph V) (x : I → V)
    (p : Equiv.Perm I) : induced G (reorder p x) = induced (induced G x) p := rfl

noncomputable def typeMass {S H : Type*} [Fintype S] [DecidableEq H]
    (mass : S → ℝ) (classify : S → H) (h : H) : ℝ :=
  ∑ x, if classify x = h then mass x else 0

theorem typeMass_nonneg {S H : Type*} [Fintype S] [DecidableEq H] (m : S → ℝ)
    (hm : ∀ x, 0 ≤ m x) (t : S → H) (h : H) : 0 ≤ typeMass m t h := by
  apply Finset.sum_nonneg
  intro x _
  split <;> simp [hm]

theorem realization_by_type {S H : Type*} [Fintype S] [Fintype H] [DecidableEq H]
    (m : S → ℝ) (t : S → H) (f : H → ℝ) :
    ∑ h, typeMass m t h * f h = ∑ x, m x * f (t x) := by
  classical
  unfold typeMass
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Arbitrary label choice among the representatives is sufficient when the price
is checked on that representative. This lemma also handles zero-weight types. -/
theorem typeMass_sum {S H : Type*} [Fintype S] [Fintype H] [DecidableEq H]
    (m : S → ℝ) (t : S → H) : ∑ h, typeMass m t h = ∑ x, m x := by
  simpa using realization_by_type m t (fun _ => (1 : ℝ))

end HybridFiniteLift
#print axioms HybridFiniteLift.sampleWeight_sum
#print axioms HybridFiniteLift.iid_exchange
#print axioms HybridFiniteLift.collision_nonedge
#print axioms HybridFiniteLift.realization_by_type

