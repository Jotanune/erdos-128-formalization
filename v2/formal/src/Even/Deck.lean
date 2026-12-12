import Even.Tables
import Verify.Split

namespace L128.Bound23.Even
open Host Flags Erdos128

/-- A root pattern selects one fixed kernel or the zero matrix. The two
extensions are evaluated by exactly the same map. -/
structure Deck where
  indices : Array Nat
  matrices : Array Kernel

def catalogue (n : Nat) (ks : List Kernel) : Deck := Id.run do
  let mut ix := Array.replicate n ks.length
  for i in [:ks.length] do
    let key := (ks[i]?.map Kernel.key).getD n
    ix := ix.setIfInBounds key i
  return ⟨ix,ks.toArray⟩

def Deck.find (d : Deck) (key : Nat) : Option Kernel :=
  d.matrices[d.indices.getD key d.matrices.size]?

def Deck.Valid (d : Deck) := ∀ a ∈ d.matrices, Kernel.Valid a
def Deck.word (d : Deck) (key x y : Nat) : Nat :=
  match d.find key with
  | none => zeroWord
  | some a => a.word x y

theorem catalogue_valid {n : Nat} {ks : List Kernel}
    (h : ∀ a ∈ ks, Kernel.Valid a) : (catalogue n ks).Valid := by
  intro a ha
  exact h a (Array.mem_toArray.mp ha)

variable {d : Deck}
theorem Deck.Valid.selected (hd : d.Valid) {key : Nat} {a : Kernel}
    (h : d.find key = some a) : Kernel.Valid a := by
  apply hd
  unfold Deck.find at h
  exact Array.mem_of_getElem? h

theorem Deck.Valid.bound (hd : d.Valid) (key x y : Nat) : small 2 (d.word key x y) := by
  unfold Deck.word
  split
  · exact zeroWord_small
  · rename_i a ha
    obtain ⟨f,h⟩ := hd.selected ha
    exact (h.get x y).1

theorem Deck.Valid.positive {I : Type*} [Fintype I] (hd : d.Valid)
    (key : Nat) (w : I → ℝ) (g : I → Nat) {p : Nat} (hp : p < 14) :
    0 ≤ ∑ i, w i * ∑ j, w j * (decoded (d.word key (g i) (g j)) p 1:ℝ) := by
  cases h : d.find key with
  | none => simp [Deck.word,h,decoded,zeroWord_lane hp]
  | some a =>
    simp only [Deck.word,h]
    exact (hd.selected h).positive w g hp

end L128.Bound23.Even
#print axioms L128.Bound23.Even.Deck.Valid.positive
