import HCInteger

namespace HybridFiniteLift.HC

open scoped BigOperators

def pos6 (i : Fin 6) : Positions := ⟨i.val, by omega⟩

def replaceAt (s : Positions → Positions) (k : Nat) (v : Positions) (i : Positions) : Positions :=
  if i.val = k then v else s i

def extendOK (q : Recipe) (G : TFGraph Positions) (s : Positions → Positions) (k : Nat) (v : Positions) : Prop :=
  (∀ i : Positions, i.val < k → s i ≠ v) ∧
  ∀ j : Fin 6, j.val < k → ∀ e : k < 6,
    G.edge (s (pos6 j)) v = expectedEdge q j ⟨k,e⟩

instance (q : Recipe) (G : TFGraph Positions) (s : Positions → Positions) (k : Nat) (v : Positions) :
    Decidable (extendOK q G s k v) := by
  unfold extendOK
  infer_instance

def traverse (q : Recipe) (G : TFGraph Positions) (admissible : (Positions → Positions) → Bool) :
    Nat → (Positions → Positions) → Bool
  | 0, s => admissible s
  | n+1, s => decide (∀ v : Positions,
        extendOK q G s (7-n) v → traverse q G admissible n (replaceAt s (7-n) v) = true)

theorem agree_extend (p : Equiv.Perm Positions) (s : Positions → Positions) (k : Nat) (hk : k < 8)
    (a : ∀ i : Positions, i.val < k → s i = p i) :
    ∀ i : Positions, i.val < k+1 → replaceAt s k (p ⟨k,hk⟩) i = p i := by
  intro i hi
  unfold replaceAt
  split
  next h => congr 1; apply Fin.ext; exact h.symm
  next h => exact a i (by omega)

theorem extend_valid (q : Recipe) (G : TFGraph Positions) (p : Equiv.Perm Positions)
    (good : mark q G (fun i => p (pos6 i)) = true)
    (s : Positions → Positions) (k : Nat) (hk : k < 8)
    (a : ∀ i : Positions, i.val < k → s i = p i) : extendOK q G s k (p ⟨k,hk⟩) := by
  have edges : ∀ i j : Fin 6, i<j → G.edge (p (pos6 i)) (p (pos6 j)) = expectedEdge q i j :=
    of_decide_eq_true good
  refine ⟨fun i hi => ?_,fun j hj e => ?_⟩
  · rw [a i hi]
    intro eq
    have := congrArg Fin.val (p.injective eq)
    change i.val = k at this
    omega
  · rw [a (pos6 j) hj]
    exact edges j ⟨k,e⟩ hj

theorem traverse_sound (q : Recipe) (G : TFGraph Positions) (admissible : (Positions → Positions) → Bool)
    (p : Equiv.Perm Positions) (good : mark q G (fun i => p (pos6 i)) = true) :
    ∀ n : Nat, n ≤ 8 → ∀ s : Positions → Positions,
      (∀ i : Positions, i.val < 8-n → s i = p i) →
      traverse q G admissible n s = true → admissible p = true := by
  intro n
  induction n with
  | zero =>
    intro _ s a pass
    have eq : s = (p : Positions → Positions) := funext (fun i => a i i.isLt)
    exact eq ▸ pass
  | succ n ih =>
    intro hn s a pass
    have hk : 7-n < 8 := by omega
    let j : Positions := ⟨7-n,hk⟩
    have ag : ∀ i : Positions, i.val < 7-n → s i = p i := by
      intro i h
      exact a i (by omega)
    have go : ∀ v : Positions, extendOK q G s (7-n) v →
        traverse q G admissible n (replaceAt s (7-n) v) = true := of_decide_eq_true pass
    refine ih (by omega) (replaceAt s (7-n) (p j)) ?_ (go (p j) (extend_valid q G p good s _ hk ag))
    intro i hi
    exact agree_extend p s (7-n) hk ag i (by omega)

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.traverse_sound
