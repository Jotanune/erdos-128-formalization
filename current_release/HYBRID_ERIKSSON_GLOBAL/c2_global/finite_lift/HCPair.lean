import HCPhys
import GramFamilyCore

namespace HybridFiniteLift.HC

open scoped BigOperators
open R3Spectral
open SparseHalfSuite

noncomputable section

def signReal (b : Bool) : ℝ := if b then 1 else -1

def adj {V : Type*} (G : TFGraph V) (x y : V) : ℝ := if G.edge x y then 1 else 0

theorem adj_symmetric {V : Type*} (G : TFGraph V) : symm (adj G) := by
  intro i j
  simp only [adj, G.symm i j]

theorem signedPart_eq {V : Type} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (p : V → Bool) (x : V) :
    HybridHC.signedPart p w x = w x * signReal (p x) := by
  cases h : p x <;> simp [HybridHC.signedPart,HybridHC.positivePart,HybridHC.negativePart,signReal,h]

theorem product_sums {V : Type*} [Fintype V] (f g : V → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

def pairPrice (edge a b c₀ c₂ : ℝ) : ℝ :=
  (edge + edge*a*b)/4 + c₀ + c₂*(a*b)

theorem weighted_pair {V : Type} [Fintype V] [DecidableEq V]
    (A : M V) (w : V → ℝ) (p : V → Bool) (norm : ∑ i,w i = 1) (c₀ c₂ : ℝ) :
    (∑ i, ∑ j, w i * w j * pairPrice (A i j) (signReal (p i)) (signReal (p j)) c₀ c₂)
      = (form A w w + form A (HybridHC.signedPart p w) (HybridHC.signedPart p w))/4 +
          c₀ + c₂*(∑ i, HybridHC.signedPart p w i)^2 := by
  let s := HybridHC.signedPart p w
  have point (i j : V) : w i * w j * pairPrice (A i j) (signReal (p i)) (signReal (p j)) c₀ c₂ =
      (w i*(A i j*w j) + s i*(A i j*s j))/4 + (w i*w j)*c₀ + (s i*s j)*c₂ := by
    simp only [s, signedPart_eq, pairPrice]
    ring
  have ff (u : V → ℝ) : (∑ i, ∑ j, u i*(A i j*u j)) = form A u u := by
    simp only [form,row,Finset.mul_sum]
  simp only [point,div_eq_mul_inv,Finset.sum_add_distrib,←Finset.sum_mul]
  rw [product_sums w w,product_sums s s,ff w,ff s,norm]
  change _ = (form A w w+form A s s)*_+_+c₂*(∑ i,s i)^2
  ring

theorem singleton_expect {V : Type*} [Fintype V] (w : V → ℝ) (f : V → ℝ) :
    expectation (Fin 1) w (fun x => f (x 0)) = ∑ v,w v*f v := by
  let e : (Fin 1 → V) ≃ V :=
    ⟨(fun u => u 0),(fun v _ => v),fun u => funext (fun j => congrArg u (Subsingleton.elim 0 j)),fun _ => rfl⟩
  change (∑ x : Fin 1 → V, (∏ j, w (x j)) * f (x 0)) = _
  simpa only [Fin.prod_univ_one] using (Fintype.sum_equiv e
    (fun x : Fin 1 → V => (∏ j, w (x j))*f (x 0)) (fun v => w v*f v)
    (fun x => by simp only [Fin.prod_univ_one]; rfl))

theorem pair_expect {V : Type*} [Fintype V] (w : V → ℝ) (f : V → V → ℝ) :
    expectation (Fin 1 ⊕ Fin 1) w (fun z => f (z (Sum.inl 0)) (z (Sum.inr 0))) =
       ∑ i, ∑ j, w i*w j*f i j := by
  rw [expectation_split]
  simp only [Sum.elim_inl,Sum.elim_inr,singleton_expect]
  rw [singleton_expect w (fun u => ∑ v,w v*f u v)]
  simp only [Finset.mul_sum,mul_assoc]

end
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.weighted_pair
#print axioms HybridFiniteLift.HC.pair_expect
