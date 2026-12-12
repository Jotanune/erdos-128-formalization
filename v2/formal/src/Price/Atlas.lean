import Price.Runs
import Bound23.TermReader

namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def chunk (n x : Nat) : List Nat :=
  (List.range n).map (fun i => (x >>> (48*i)) % 281474976710656)

def readRow (n : Nat) (xs : List Nat) : List Nat :=
  ((xs.flatMap (chunk 192)).take n)

def rows (b : List (List Nat)) : Tray := b.toArray

open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes in
elab "atlasData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  let mut i := 0
  let mut cols := #[]
  for _ in [:45] do
    unless i+2 ≤ bytes.size do throwError "Incomplete row"
    let n := bytes[i]!.toNat + 256*bytes[i+1]!.toNat
    i := i+2
    unless i+6*n ≤ bytes.size do throwError "Incomplete data"
    let mut pieces := #[]
    for j in [:(n+191)/192] do
      let x := wordAt bytes (i+1152*j) (min 1152 (6*n-1152*j)) 18
      pieces := pieces.push (mkRawNatLit x)
    i := i+6*n
    cols := cols.push (mkApp2 (mkConst ``readRow) (mkRawNatLit n) (listOf ``Nat pieces))
  unless i == bytes.size do throwError "Trailing data"
  return mkApp (mkConst ``rows) (cols.foldr (fun a z =>
    mkApp2 (mkApp (mkConst ``List.cons [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))) a z)
    (mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))))

abbrev Sheet := ℕ → Tray
def Proof (l u : ℕ) (s : Sheet) : Prop :=
  ∀ i, l ≤ i → i < u → Correct (book8.get i) (s i)
def check (l u : ℕ) (s : Sheet) : Bool :=
  each (u-l) (fun j => test (book8.get (l+j)) (s (l+j)))

def combine {α : Type} (m : ℕ) (s t : ℕ → α) : ℕ → α :=
  fun i => if i < m then s i else t i

theorem confirm {l u : ℕ} {s : Sheet} (h : check l u s = true) : Proof l u s := by
  intro i hi hu
  have H := each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hi] at H
  exact test_sound H

theorem join {l m u : ℕ} {s t : Sheet} (h : Proof l m s) (k : Proof m u t) :
    Proof l u (combine m s t) := by
  intro i hi hu
  unfold combine
  split_ifs with h₁
  · exact h i hi h₁
  · exact k i (by omega) hu

end L128.Bound23.Price
#print axioms L128.Bound23.Price.confirm
