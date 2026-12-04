import HCVerticalFlags

namespace HybridFiniteLift.HC.Vertical

inductive Decision where
  | no
  | yes
  | branch (i : Fin 6) (low high : Decision)

def decisionBit : Decision → Nat → Bool
 | .no, _ => false
 | .yes, _ => true
 | .branch i lo hi, m => if m.testBit i.val then decisionBit hi m else decisionBit lo m

def decisionPlane : Decision → (Fin 6 → Nat) → Nat
 | .no, _ => 0
 | .yes, _ => full
 | .branch i lo hi, p => ((full ^^^ p i) &&& decisionPlane lo p) ||| (p i &&& decisionPlane hi p)

theorem decide_planes (d : Decision) (p : Fin 6 → Nat) (h : Fin 410) :
    (decisionPlane d p).testBit h.val = decisionBit d (readCode p h.val) := by
  induction d with
  | no => simp [decisionPlane,decisionBit]
  | yes => simp [decisionPlane,decisionBit,every_host]
  | branch i l r hl hr =>
    simp only [decisionPlane,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,hl,hr,every_host,
      decisionBit,readCode,Catalogue.pack_bit]
    cases hw : (p i).testBit h.val <;> simp [hw]

theorem same_as_sign (q : Recipe) (d : Decision) (checked : ∀ i : Fin 64, decisionBit d i.val =
      q.positiveMasks.testBit i.val) (p : Fin 6 → Nat) (h : Fin 410) :
    (decisionPlane d p).testBit h.val = (signLane q p).testBit h.val :=
  (decide_planes d p h).trans ((checked ⟨readCode p h.val,Catalogue.pack_lt 6 _⟩).trans (signal q p h).symm)

end HybridFiniteLift.HC.Vertical
#print axioms HybridFiniteLift.HC.Vertical.same_as_sign
