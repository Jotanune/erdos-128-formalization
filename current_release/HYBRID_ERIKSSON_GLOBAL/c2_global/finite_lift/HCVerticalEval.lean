import HCDecisionTree
import HCVerticalScore

namespace HybridFiniteLift.HC.Vertical

def agreeWord (tree : Decision) (d : Geometry) (active w : Nat) : Nat :=
  active &&& (full ^^^ ((decisionPlane tree (fun i => d.left (vertex6 w i))) ^^^
    (decisionPlane tree (fun i => d.right (vertex6 w i)))))

def words (q : Recipe) : List Nat := (own (owner q.rootCode)).map (fun r => rankedWords.getD r.val 0)

def scalarEvents (active edge : Nat) (agrees : List Nat) : List Events :=
  agrees.map (fun v => ⟨active,v,v &&& edge⟩)

theorem scalar_agrees (q : Recipe) (tree : Decision) (checked : ∀ i : Fin 64,
    decisionBit tree i.val = q.positiveMasks.testBit i.val) (d : Geometry) (e : Nat)
    (a : Nat) (ha : a=classLane d (ownerFin q)) (h : Fin 410) (r : Fin 720) :
    contribution ⟨a,agreeWord tree d a (rankedWords.getD r.val 0),
      agreeWord tree d a (rankedWords.getD r.val 0) &&& e⟩ h = contribution (makeEvents q d e r) h := by
  subst a
  simp only [contribution,makeEvents,agreeWord,Nat.testBit_and,Nat.testBit_xor,
    same_as_sign q tree checked]

theorem priced_agrees (q : Recipe) (tree : Decision) (checked : ∀ i : Fin 64,
    decisionBit tree i.val = q.positiveMasks.testBit i.val) (d : Geometry)
    (e a : Nat) (ha : a=classLane d (ownerFin q)) (agrees slots : List Nat) (h : Fin 410)
    (order : slots=words q) (evaluated : slots.map (agreeWord tree d a) = agrees) :
    allScores (scalarEvents a e agrees) h = allScores (eventStream q d e) h := by
  rw [←total_score,←total_score,←evaluated,order]
  have aux (rs : List (Fin 720)) :
      ((scalarEvents a e ((rs.map (fun r => rankedWords.getD r.val 0)).map (agreeWord tree d a))).map
        (fun z => contribution z h)).sum =
      ((rs.map (makeEvents q d e)).map (fun z => contribution z h)).sum := by
    induction rs with
    | nil => rfl
    | cons r s ih =>
      change contribution ⟨_,_,_⟩ h + _ = contribution (makeEvents q d e r) h + _
      exact congrArg₂ ((· + ·) : Int → Int → Int) (scalar_agrees q tree checked d e a ha h r) ih
  exact aux _

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.priced_agrees
