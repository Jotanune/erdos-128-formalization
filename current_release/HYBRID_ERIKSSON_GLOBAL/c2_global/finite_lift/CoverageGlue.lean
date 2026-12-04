import CatalogueData
import OrbitEight
import Lean.Elab.Tactic.Omega

namespace HybridFiniteLift.Catalogue

theorem joinRange {P : Nat → Prop} (start a b : Nat)
    (left : ∀ j : Fin a, P (start+j.val))
    (right : ∀ j : Fin b, P (start+a+j.val)) :
    ∀ j : Fin (a+b), P (start+j.val) := by
  intro j
  by_cases h : j.val < a
  · exact left ⟨j.val,h⟩
  · have hj := j.isLt
    have d : j.val-a < b := by omega
    have v := right ⟨j.val-a,d⟩
    change P (start+a+(j.val-a)) at v
    simpa only [show start+a+(j.val-a) = start+j.val by omega] using v

theorem graph_ext {V : Type*} {g h : TFGraph V}
    (eq : ∀ i j, g.edge i j = h.edge i j) : g = h := by
  cases g with
  | mk g _ _ _ =>
    cases h with
    | mk h _ _ _ =>
      have same : g = h := funext (fun i => funext (fun j => eq i j))
      cases same
      rfl

theorem empty_covered : Covers 0 hosts0 := by
  intro g
  refine ⟨⟨0,by decide⟩,Equiv.refl _,?_⟩
  intro a
  exact Fin.elim0 a

end HybridFiniteLift.Catalogue

