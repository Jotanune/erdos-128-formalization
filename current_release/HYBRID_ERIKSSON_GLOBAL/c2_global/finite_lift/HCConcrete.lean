import HCPair
import CatalogueCore

namespace HybridFiniteLift.HC

open scoped BigOperators
open R3Spectral SparseHalfSuite

structure Recipe where
  rootCode : Nat
  positiveMasks : Nat
  ellNum : Nat
  ellDen : Nat
  num_pos : 0 < ellNum
  den_pos : 0 < ellDen
  weightNum : Nat
  weightDen : Nat

def pairBit (i j : Nat) := i*(12-i-1)/2+(j-i-1)

def expectedEdge (q : Recipe) (i j : Fin 6) : Bool := q.rootCode.testBit (pairBit i.val j.val)

def mark {V : Type*} (q : Recipe) (G : TFGraph V) (r : Fin 6 → V) : Bool :=
  decide (∀ i j : Fin 6, i < j → G.edge (r i) (r j) = expectedEdge q i j)

def pick {V : Type*} (q : Recipe) (G : TFGraph V) (r : Fin 6 → V) (v : V) : Bool :=
  q.positiveMasks.testBit (Catalogue.pack 6 (fun j => G.edge (r j) v))

abbrev Slots := Fin 6 ⊕ (Fin 1 ⊕ Fin 1)

def slots : Slots ≃ Positions := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

noncomputable section

def ell (q : Recipe) : ℝ := (q.ellNum:ℝ)/(q.ellDen:ℝ)
theorem ell_pos (q : Recipe) : 0 < ell q :=
  div_pos (by exact_mod_cast q.num_pos) (by exact_mod_cast q.den_pos)

def k₀ (q : Recipe) (b cap : ℝ) : ℝ := (cap/2-4*b)*ell q/2-2*b
def k₂ (q : Recipe) (b cap : ℝ) : ℝ := (cap/2-4*b)/(2*ell q)-2*b

def rooted {V : Type*} (q : Recipe) (G : TFGraph V) (b cap : ℝ) (z : Slots → V) : ℝ :=
  let r := fun j => z (.inl j)
  let v := z (.inr (.inl 0))
  let t := z (.inr (.inr 0))
  if mark q G r then
    pairPrice (adj G v t) (signReal (pick q G r v)) (signReal (pick q G r t)) (k₀ q b cap) (k₂ q b cap)
  else 0

def host (q : Recipe) (b cap : ℝ) (H : TFGraph Positions) : ℝ := rooted q H b cap slots

theorem concrete_rooted {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (hw : capacities w) (G : TFGraph V) (q : Recipe) (b cap : ℝ)
    (bad : b ≤ beta (adj G) w) (density : energy (adj G) w ≤ cap/2) (risk : 0 ≤ cap/2-4*b) :
    0 ≤ expectation Slots w (rooted q G b cap) := by
  rw [expectation_split]
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg (sampleWeight_nonneg hw.1 r)
  by_cases hm : mark q G r = true
  · simp only [rooted,Sum.elim_inl,Sum.elim_inr,hm,if_true]
    rw [pair_expect w (fun v t => pairPrice (adj G v t) (signReal (pick q G r v)) (signReal (pick q G r t)) (k₀ q b cap) (k₂ q b cap)),weighted_pair (adj G) w (pick q G r) hw.2]
    exact HybridHC.signedCut (adj G) (adj_symmetric G) w hw (pick q G r)
      (ell q) b cap (ell_pos q) bad density risk
  · simp only [rooted,Sum.elim_inl,Sum.elim_inr,hm,if_false]
    simp [expectation]

theorem physical_host {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (hw : capacities w) (G : TFGraph V) (q : Recipe) (b cap : ℝ)
    (bad : b ≤ beta (adj G) w) (density : energy (adj G) w ≤ cap/2) (risk : 0 ≤ cap/2-4*b) :
    0 ≤ expectation Positions w (fun x => orbit8 (host q b cap) (induced G x)) := by
  rw [expectation_orbit]
  change 0 ≤ expectation Positions w (fun x => rooted q G b cap (fun j => x (slots j)))
  rw [C243.expectation_reindex]
  exact concrete_rooted w hw G q b cap bad density risk

end
end HybridFiniteLift.HC

#print axioms HybridFiniteLift.HC.physical_host
