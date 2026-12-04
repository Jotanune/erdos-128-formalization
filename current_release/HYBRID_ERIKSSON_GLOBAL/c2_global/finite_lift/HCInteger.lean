import HCRecipeData

namespace HybridFiniteLift.HC

open scoped BigOperators
open R3Spectral SparseHalfSuite

def tick {V : Type*} (q : Recipe) (G : TFGraph V) (z : Slots → V) : Int :=
  let r := fun j => z (.inl j)
  let v := z (.inr (.inl 0))
  let t := z (.inr (.inr 0))
  if mark q G r then
    let eq := pick q G r v == pick q G r t
    (if G.edge v t && eq then 320000 else 0) - 29851 + (if eq then 289664 else -289664)
  else 0

def evalDen : Nat := 640000 * 40320

def rawTotal (q : Recipe) (G : TFGraph Positions) : Int :=
  ∑ p : Equiv.Perm Positions, tick q G (fun j => p (slots j))

noncomputable section

def threshold : ℝ := 243/10000
def cap : ℝ := 3197/10000

theorem on_grid (q : Recipe) (h : q ∈ actual) : ell q = 1/16 := by
  simp only [actual,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;>
    norm_num [ell,hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,hc8,hc9,hc10,hc11,hc12,hc13]

theorem tick_exact {V : Type*} (q : Recipe) (G : TFGraph V) (z : Slots → V)
    (h : ell q = 1/16) :
    rooted q G threshold cap z = (tick q G z : ℝ) / 640000 := by
  let r := fun j : Fin 6 => z (.inl j)
  let v := z (.inr (.inl 0))
  let t := z (.inr (.inr 0))
  change (if mark q G r then pairPrice (adj G v t) (signReal (pick q G r v))
      (signReal (pick q G r t)) (k₀ q threshold cap) (k₂ q threshold cap) else 0) =
    ((if mark q G r then (if G.edge v t && (pick q G r v == pick q G r t) then (320000:Int) else 0) -
      29851 + (if pick q G r v == pick q G r t then 289664 else -289664) else 0 : Int) : ℝ)/640000
  cases hm : mark q G r <;> cases hv : pick q G r v <;> cases ht : pick q G r t <;>
    cases he : G.edge v t <;> norm_num [adj,pairPrice,signReal,he,h,k₀,k₂,threshold,cap]

theorem exact_price (q : Recipe) (H : TFGraph Positions) (h : q ∈ actual) :
    orbit8 (host q threshold cap) H = (rawTotal q H : ℝ)/(evalDen : ℝ) := by
  let T (p : Equiv.Perm Positions) := tick q H (fun j => p (slots j))
  have one (p : Equiv.Perm Positions) :
      host q threshold cap (induced H p) = (T p : ℝ)/640000 :=
    tick_exact q H (fun j => p (slots j)) (on_grid q h)
  change (∑ p : Equiv.Perm Positions, host q threshold cap (induced H p)) /40320 = _
  simp only [one, rawTotal, evalDen, Nat.cast_mul, Nat.cast_ofNat,Int.cast_sum,
    div_eq_mul_inv,←Finset.sum_mul,T]
  ring

theorem actual_positive {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ)
    (hw : capacities w) (G : TFGraph V) (bad : threshold ≤ beta (adj G) w)
    (density : energy (adj G) w ≤ cap/2) (q : Recipe) :
    0 ≤ expectation Positions w (fun x => orbit8 (host q threshold cap) (induced G x)) :=
  physical_host w hw G q threshold cap bad density (by norm_num [threshold,cap])

end
end HybridFiniteLift.HC

#print axioms HybridFiniteLift.HC.exact_price
#print axioms HybridFiniteLift.HC.actual_positive
