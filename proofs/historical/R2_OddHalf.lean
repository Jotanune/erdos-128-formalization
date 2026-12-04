import R2_Sphere
namespace R2Odd
def extra (x : Nat) := if x=1 then 1 else 0
theorem localCost (x y : Nat) (hx : x≤2) (hy : y≤2) (h : x≠1 ∨ y≠1) :
    x+extra x+y+extra y≤2+x*y := by
  have a : x=0 ∨ x=1 ∨ x=2 := by omega
  have b : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases a with h1|h1|h1 <;> rcases b with h2|h2|h2 <;> subst x <;> subst y <;> simp [extra] at *

def aug (es : List (Nat × Nat)) :=
  (es.map fun (p : Nat × Nat) => p.1+extra p.1+p.2+extra p.2).sum
def prodSum (es : List (Nat × Nat)) := (es.map fun (p : Nat × Nat) => p.1*p.2).sum

theorem cycleCost (es : List (Nat × Nat))
    (ok : ∀ p ∈ es, p.1≤2 ∧ p.2≤2 ∧ (p.1≠1 ∨ p.2≠1)) :
    aug es≤2*es.length+prodSum es := by
  induction es with
  | nil => decide
  | cons p l ih =>
    obtain ⟨hl,hr,hd⟩ := ok p List.mem_cons_self
    have a := localCost _ _ hl hr hd
    have b := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    simp only [aug,prodSum,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
    omega

/-- At a vertex of the uniform half polytope on an odd cycle, the doubled
occupancies sum to n and precisely one equals one. Each site appears at
both ends across the edge list, hence the augmented sum is 2*n+2. -/
theorem physicalOddLower (es : List (Nat × Nat))
    (ok : ∀ p ∈ es, p.1≤2 ∧ p.2≤2 ∧ (p.1≠1 ∨ p.2≠1))
    (endpoints : aug es=2*es.length+2) : 2≤prodSum es := by
  have h := cycleCost es ok
  omega
#print axioms physicalOddLower
end R2Odd
