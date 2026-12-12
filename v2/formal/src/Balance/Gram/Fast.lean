import Balance.Gram.Grouped

/-! A single pass through the permutation list. The edge tests are
shared by three root sizes. Correctness is definitional on each sample. -/
namespace L128.Balance.Gram
open Host Host.Plain
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

@[noinline] def atBit (b : Bool) (k : Nat) := if b then (1:Nat) <<< k else 0

def readAll (d1 d3 d5 : Booklet) (g i : Nat) : Int :=
  let p0 := atPos i 0
  let p1 := atPos i 1
  let p2 := atPos i 2
  let p3 := atPos i 3
  let p4 := atPos i 4
  let p5 := atPos i 5
  let p6 := atPos i 6
  let b01 := edge g p0 p1
  let b02 := edge g p0 p2
  let b03 := edge g p0 p3
  let b04 := edge g p0 p4
  let b05 := edge g p0 p5
  let b06 := edge g p0 p6
  let b12 := edge g p1 p2
  let b13 := edge g p1 p3
  let b14 := edge g p1 p4
  let b15 := edge g p1 p5
  let b16 := edge g p1 p6
  let b23 := edge g p2 p3
  let b24 := edge g p2 p4
  let b25 := edge g p2 p5
  let b26 := edge g p2 p6
  let b34 := edge g p3 p4
  let b35 := edge g p3 p5
  let b36 := edge g p3 p6
  let b45 := edge g p4 p5
  let b46 := edge g p4 p6
  let b56 := edge g p5 p6
  let z1 := d1.word (0 + ((0) <<< 0))
    ((0 + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0)) <<< 1) + ((0 + (atBit b03 0)) <<< 2)) + ((0 + ((0) <<< 0) + ((0 + (atBit b12 0)) <<< 0) + ((0 + (atBit b13 0) + (atBit b23 1)) <<< 1)) <<< 3))
    ((0 + ((0 + (atBit b04 0)) <<< 0) + ((0 + (atBit b05 0)) <<< 1) + ((0 + (atBit b06 0)) <<< 2)) + ((0 + ((0) <<< 0) + ((0 + (atBit b45 0)) <<< 0) + ((0 + (atBit b46 0) + (atBit b56 1)) <<< 1)) <<< 3))
  let z3 := d3.word (0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 1))
    ((0 + ((0 + (atBit b03 0) + (atBit b13 1) + (atBit b23 2)) <<< 0) + ((0 + (atBit b04 0) + (atBit b14 1) + (atBit b24 2)) <<< 3)) + ((0 + ((0) <<< 0) + ((0 + (atBit b34 0)) <<< 0)) <<< 6))
    ((0 + ((0 + (atBit b05 0) + (atBit b15 1) + (atBit b25 2)) <<< 0) + ((0 + (atBit b06 0) + (atBit b16 1) + (atBit b26 2)) <<< 3)) + ((0 + ((0) <<< 0) + ((0 + (atBit b56 0)) <<< 0)) <<< 6))
  let z5 := d5.word (0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 1) + ((0 + (atBit b03 0) + (atBit b13 1) + (atBit b23 2)) <<< 3) + ((0 + (atBit b04 0) + (atBit b14 1) + (atBit b24 2) + (atBit b34 3)) <<< 6))
    ((0 + ((0 + (atBit b05 0) + (atBit b15 1) + (atBit b25 2) + (atBit b35 3) + (atBit b45 4)) <<< 0)) + ((0 + ((0) <<< 0)) <<< 5))
    ((0 + ((0 + (atBit b06 0) + (atBit b16 1) + (atBit b26 2) + (atBit b36 3) + (atBit b46 4)) <<< 0)) + ((0 + ((0) <<< 0)) <<< 5))
  z1 + z3 + z5

theorem readAll_eq (d1 d3 d5 : Booklet) (g i : Nat) :
    readAll d1 d3 d5 g i = atom d1 d3 d5 g i := by
  rfl

def fast (s n : ℕ) : Bool :=
  each n fun i => grouped (readAll one three five (book7.get (s+i))) == costs (s+i)

theorem fast_eq (s n : ℕ) : fast s n = validate s n := by
  have E (a b c : Booklet) (g : Nat) : readAll a b c g = atom a b c g :=
    funext (readAll_eq a b c g)
  simp only [fast,E,grouped_eq,validate]

end L128.Balance.Gram
#print axioms L128.Balance.Gram.readAll_eq
#print axioms L128.Balance.Gram.fast_eq
