import Rigidity_SecondMap
import Rigidity_SecondSwaps
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.SecondOccurrence
open Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I]

theorem class_bill (φ : I→Fin 25) (w : V I) (S : Finset (Fin 25)) :
    value (push φ w) S=value w (univ.filter (fun x=>φ x∈S)) := by
  have eq:=push_test φ w (fun k=>if k∈S then 1 else 0)
  simpa [value,mul_ite,sum_filter] using eq

theorem constraints {E : I→I→Prop} [DecidableRel E] {t : Fin 12→I} {φ : I→Fin 25} (m : PatternMap E t φ)
    (w : V I) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) :
    (∀ k,value (push φ w) (star k)=1/3) ∧ (∀ S,meeting S → value (push φ w) S≤1/3) := by
  constructor
  · intro k;rw [class_bill,←reg (t k)]
    unfold value row matrixOf;rw [sum_filter]
    apply sum_congr rfl;intro x _
    by_cases h : E (t k) x
    · simp [star,(m.trace k x).mpr h,h]
    · have off : k∉pattern (φ x) := fun mem=>h ((m.trace k x).mp mem)
      simp [star,off,h]
  · intro S valid;rw [class_bill];apply high
    intro x hx y hy edge;exact valid _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (m.edge x y edge)

theorem swap_price {a b : Fin 25} {k : Fin 12} (check : swapValid a b k) (p : V (Fin 25))
    (eq : value p (star k)=1/3) (upper : ∀ S,meeting S → value p S≤1/3) : p b≤p a := by
  rcases check with ⟨hit,absent,valid⟩
  have fresh : b∉(star k).erase a := fun e=>absent (mem_of_mem_erase e)
  have old := sum_erase_add (s:=star k) p hit
  have new := upper _ valid
  simp only [value,sum_insert fresh] at new
  change (∑ j∈star k,p j)=1/3 at eq
  linarith only [new,old,eq]

theorem equal_exclusive_shores {E : I→I→Prop} [DecidableRel E] {t : Fin 12→I} {φ : I→Fin 25}
    (m : PatternMap E t φ) (w : V I) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3) (i : Fin 8) :
    push φ w (left i)=push φ w (right i) := by
  obtain ⟨stars,caps⟩:=constraints m w reg high
  exact le_antisymm (swap_price (exchanges i).2 _ (stars _) caps)
    (swap_price (exchanges i).1 _ (stars _) caps)

end
end SparseHalfSuite.Graphon.SecondOccurrence
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.class_bill
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.constraints
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.swap_price
#print axioms SparseHalfSuite.Graphon.SecondOccurrence.equal_exclusive_shores

