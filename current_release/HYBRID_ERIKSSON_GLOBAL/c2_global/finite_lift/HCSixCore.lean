import HCSixData
import CoverageGlue

namespace HybridFiniteLift.HC

def vertex6 (word : Nat) (i : Fin 6) : Fin 6 :=
  ⟨((word >>> (3*i.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

def rankCorrect (j : Nat) : Prop :=
  let r : Fin 720 := ⟨j%720,Nat.mod_lt _ (by decide)⟩
  ∀ i : Fin 6, vertex6 (rankedWords.getD j 0) i = rankValue 6 r i

instance (j : Nat) : Decidable (rankCorrect j) := by unfold rankCorrect; infer_instance

def literalImage (mat w : Nat) := Catalogue.pack 15 (fun t =>
  mat.testBit (6*(vertex6 w (lhs t)).val + (vertex6 w (rhs t)).val))

def imagesCorrect (mat : Nat) (row : Array Nat) (j : Nat) : Prop :=
  row.getD j 0 = literalImage mat (rankedWords.getD j 0)

instance (mat : Nat) (row : Array Nat) (j : Nat) : Decidable (imagesCorrect mat row j) :=
  inferInstanceAs (Decidable (_ = _))

theorem image_on_core (q : Recipe) (hq : q ∈ actual) (c : Nat) (hc : Catalogue.matrixValid 6 c)
    (row : Array Nat) (hrow : ∀ r : Fin 720, imagesCorrect c row r.val)
    (ranks : ∀ j : Fin 720,rankCorrect j.val) (r : Fin 720) :
    mark q (Catalogue.decode 6 c hc) (unrank 6 r) = true ↔ row.getD r.val 0 = q.rootCode := by
  rw [marked_actual q hq]
  have equal (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
    have d := ranks r i
    rw [unrank_apply]
    symm
    simpa only [Nat.mod_eq_of_lt r.isLt] using d
  rw [hrow r]
  change Catalogue.pack 15 (fun t => c.testBit (6*((unrank 6 r) (lhs t)).val + ((unrank 6 r) (rhs t)).val)) =
      q.rootCode ↔ _
  simp only [equal,literalImage]

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.image_on_core
