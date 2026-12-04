import HCSixCore

namespace HybridFiniteLift.HC

open scoped BigOperators

def compressedProfile (c : Nat) (hc : Catalogue.matrixValid 6 c) (left right : Nat) (e : Bool) : Profile :=
  ⟨Catalogue.decode 6 c hc,fun i => left.testBit i.val,fun i => right.testBit i.val,e⟩

def signFor (q : Recipe) (m perm : Nat) : Bool :=
  q.positiveMasks.testBit (Catalogue.pack 6 (fun i => m.testBit (vertex6 perm i).val))

def tickFromWord (q : Recipe) (image perm left right : Nat) (e : Bool) : Int :=
  if image = q.rootCode then
    let eq := signFor q left perm == signFor q right perm
    (if e && eq then 320000 else 0)-29851+(if eq then 289664 else -289664)
  else 0

def compressedTotal (q : Recipe) (row : Array Nat) (u v : Nat) (e : Bool) : Int :=
  ∑ r : Fin 720, tickFromWord q (row.getD r.val 0) (rankedWords.getD r.val 0) u v e

theorem model_price (q : Recipe) (hq : q ∈ actual) (c : Nat) (hc : Catalogue.matrixValid 6 c)
    (row : Array Nat) (hrow : ∀ r : Fin 720, imagesCorrect c row r.val)
    (ranks : ∀ j : Fin 720,rankCorrect j.val) (u v : Nat) (e : Bool) :
    profileTotal q (compressedProfile c hc u v e) = compressedTotal q row u v e := by
  rw [profileTotal,rank_sum 6]
  apply Finset.sum_congr rfl
  intro r _
  have bound (i : Fin 6) : unrank 6 r i = vertex6 (rankedWords.getD r.val 0) i := by
    rw [unrank_apply]
    symm
    simpa only [Nat.mod_eq_of_lt (show r.val < 720 from r.isLt)] using ranks r i
  have markGood := image_on_core q hq c hc row hrow ranks r
  by_cases hm : row.getD r.val 0 = q.rootCode
  · have yes := markGood.mpr hm
    simp only [profileTick,compressedProfile,yes,if_true,tickFromWord,hm,signFor,bound]
  · have off : mark q (Catalogue.decode 6 c hc) (unrank 6 r) = false := by
      cases h0 : mark q (Catalogue.decode 6 c hc) (unrank 6 r)
      · rfl
      · exact False.elim (hm (markGood.mp h0))
    simp only [profileTick,compressedProfile,off,Bool.false_eq_true,if_false,tickFromWord,hm]

end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.model_price
