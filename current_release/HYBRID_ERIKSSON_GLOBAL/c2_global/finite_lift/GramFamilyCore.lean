import Prices243
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace HybridFiniteLift.Grams
open scoped BigOperators

structure Recipe where
  roots : Nat
  tail : Nat
  rootCode : Nat
  flags : Array (Nat × Nat)
  coeff : Array Int
  weightNum : Nat
  weightDen : Nat
  fits : roots + (tail + tail) = 8

def packedAdj {n : Nat} (H : TFGraph (Fin n)) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val < j.val ∧ H.edge i j = true then
      2^(i.val*(2*n-i.val-1)/2+(j.val-i.val-1)) else 0

def flagCoeff (q : Recipe) (c : Nat) : Int :=
  q.flags.foldl (fun saved entry =>
    if entry.1 = c then q.coeff.getD entry.2 0 else saved) 0

noncomputable def gate {V : Type*} (q : Recipe) (G : TFGraph V) (r : Fin q.roots → V) : ℝ :=
  if packedAdj (induced G r) = q.rootCode then 1 else 0

noncomputable def flag {V : Type*} (q : Recipe) (G : TFGraph V)
    (r : Fin q.roots → V) (u : Fin q.tail → V) : ℝ :=
  (flagCoeff q (packedAdj (induced G (Fin.addCases r u))) : ℝ)

def slots (q : Recipe) (fit : q.roots+(q.tail+q.tail)=8) :
    (Fin q.roots ⊕ (Fin q.tail ⊕ Fin q.tail)) ≃ Positions :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr fit))

noncomputable def host (q : Recipe) (fit : q.roots+(q.tail+q.tail)=8)
    (H : TFGraph Positions) : ℝ := rootedProduct (gate q H) (flag q H) (slots q fit)

theorem gate_natural {I V : Type*} (q : Recipe) (G : TFGraph V) (x : I → V)
    (r : Fin q.roots → I) : gate q (induced G x) r = gate q G (x ∘ r) := rfl

theorem flag_natural {I V : Type*} (q : Recipe) (G : TFGraph V) (x : I → V)
    (r : Fin q.roots → I) (u : Fin q.tail → I) :
    flag q (induced G x) r u = flag q G (x ∘ r) (x ∘ u) := by
  have join : x ∘ Fin.addCases r u = Fin.addCases (x ∘ r) (x ∘ u) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp
  change (flagCoeff q (packedAdj (induced G (x ∘ Fin.addCases r u))) : ℝ) = _
  rw [join]
  rfl

theorem weighted_gram {V : Type*} [Fintype V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (G : TFGraph V) (q : Recipe) (fit : q.roots+(q.tail+q.tail)=8) :
    0 ≤ (q.weightNum:ℝ)/(q.weightDen:ℝ) *
    expectation Positions w (fun x => orbit8 (host q fit) (induced G x)) := by
  apply mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [expectation_orbit]
  have translated (x : Positions → V) : host q fit (induced G x) =
      rootedProduct (gate q G) (flag q G) (fun a => x (slots q fit a)) := by
    simp only [host, rootedProduct, gate_natural, flag_natural, Function.comp_def]
  simp only [translated]
  rw [C243.expectation_reindex]
  apply rooted_gram_nonneg _ hw
  intro r
  unfold gate
  split <;> norm_num

end HybridFiniteLift.Grams
#print axioms HybridFiniteLift.Grams.weighted_gram

