import Rigidity_KernelAlternatives
import Rigidity_KernelCubePrices

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
open CubePurchase
noncomputable section

def packWord (a b c : Bool) : Fin 8 :=
  if c then (if b then (if a then 7 else 6) else (if a then 5 else 4))
  else if b then (if a then 3 else 2) else (if a then 1 else 0)

def bitAt (i : Fin 8) (k : Fin 3) : Bool := i.val.testBit k.val
def sideNumber : Fin 3 ⊕ Fin 3 → Fin 6
  | .inl k => ⟨2*k.val+1,by omega⟩
  | .inr k => ⟨2*k.val,by omega⟩
def sideIndex (j : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if j.val%2=1 then .inl ⟨j.val/2,by omega⟩ else .inr ⟨j.val/2,by omega⟩

def narrow (w : Fin 8) : ShoreLabel (Fin 3) → Host
  | .inl (.inl false) => .inl w
  | .inl (.inl true) => .inr 0
  | .inl (.inr j) => .inr (sideNumber (.inl j))
  | .inr j => .inr (sideNumber (.inr j))

theorem lookup_bits : ∀ a b c, ∀ k : Fin 3, bitAt (packWord a b c) k = (![a,b,c] : Fin 3 → Bool) k := by decide
theorem lookup_sides : (∀ j, sideNumber (sideIndex j) = j) ∧ (∀ t, sideIndex (sideNumber t) = t) ∧
    (∀ i k, bitHit i (sideNumber (.inl k)) = bitAt i k) ∧
    (∀ i k, bitHit i (sideNumber (.inr k)) = !bitAt i k) := by decide

theorem narrow_blocks : ∀ w t, t ≠ restLabel →
    (∀ j, narrow w t = .inr j ↔ t = outsideLabel (sideIndex j)) ∧
    (∀ i, narrow w t = .inl i ↔ t = coreLabel ∧ w = i) := by decide

theorem narrow_core : ∀ w t, (narrow w t).isLeft = true ↔ t = coreLabel := by decide

variable {X : Type} [MeasurableSpace X]

def wordMap (s : Fin 3 → MeasSet X) (x : X) : Fin 8 := by
  classical
  exact packWord (decide (x ∈ (s 0).val)) (decide (x ∈ (s 1).val)) (decide (x ∈ (s 2).val))

theorem word_bits (s : Fin 3 → MeasSet X) (x : X) (k : Fin 3) :
    bitAt (wordMap s x) k = true ↔ x ∈ (s k).val := by
  classical
  unfold wordMap
  rw [lookup_bits]
  fin_cases k <;> simp

theorem measurable_word (s : Fin 3 → MeasSet X) : Measurable (wordMap s) := by
  classical
  have b (j : Fin 3) : Measurable (fun x => decide (x ∈ (s j).val)) := by
    apply measurable_to_countable'
    intro k
    cases k
    · convert (s j).property.compl using 1; ext x; simp
    · convert (s j).property using 1; ext x; simp
  let f := fun x => (decide (x ∈ (s 0).val),decide (x ∈ (s 1).val),decide (x ∈ (s 2).val))
  have mf : Measurable f := (b 0).prodMk ((b 1).prodMk (b 2))
  exact (measurable_of_countable (fun p : Bool × Bool × Bool => packWord p.1 p.2.1 p.2.2)).comp mf

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.lookup_bits
#print axioms SparseHalfSuite.Graphon.lookup_sides
#print axioms SparseHalfSuite.Graphon.narrow_blocks
#print axioms SparseHalfSuite.Graphon.narrow_core
#print axioms SparseHalfSuite.Graphon.word_bits
#print axioms SparseHalfSuite.Graphon.measurable_word

