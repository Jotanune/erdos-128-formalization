import Even.Assemble

/-! A single pass through the permutation list. The edge tests are
shared by four root sizes. Correctness is definitional on each sample. -/
namespace L128.Bound23.Even
open Host
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

@[noinline] def atBit (b : Bool) (k : Nat) := if b then (1:Nat) <<< k else 0

def atom (d0 d2 d4 d6 : Deck) (g i : Nat) : Nat :=
  let p0 := atPos i 0
  let p1 := atPos i 1
  let p2 := atPos i 2
  let p3 := atPos i 3
  let p4 := atPos i 4
  let p5 := atPos i 5
  let p6 := atPos i 6
  let p7 := atPos i 7
  let b01 := edge g p0 p1
  let b02 := edge g p0 p2
  let b03 := edge g p0 p3
  let b04 := edge g p0 p4
  let b05 := edge g p0 p5
  let b06 := edge g p0 p6
  let b07 := edge g p0 p7
  let b12 := edge g p1 p2
  let b13 := edge g p1 p3
  let b14 := edge g p1 p4
  let b15 := edge g p1 p5
  let b16 := edge g p1 p6
  let b17 := edge g p1 p7
  let b23 := edge g p2 p3
  let b24 := edge g p2 p4
  let b25 := edge g p2 p5
  let b26 := edge g p2 p6
  let b27 := edge g p2 p7
  let b34 := edge g p3 p4
  let b35 := edge g p3 p5
  let b36 := edge g p3 p6
  let b37 := edge g p3 p7
  let b45 := edge g p4 p5
  let b46 := edge g p4 p6
  let b47 := edge g p4 p7
  let b56 := edge g p5 p6
  let b57 := edge g p5 p7
  let b67 := edge g p6 p7
  let z0 := d0.word (0)
    ((0 + ((0) <<< 0) + ((0) <<< 0) + ((0) <<< 0) + ((0) <<< 0)) + ((0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 1) + ((0 + (atBit b03 0) + (atBit b13 1) + (atBit b23 2)) <<< 3)) <<< 0))
    ((0 + ((0) <<< 0) + ((0) <<< 0) + ((0) <<< 0) + ((0) <<< 0)) + ((0 + ((0) <<< 0) + ((0 + (atBit b45 0)) <<< 0) + ((0 + (atBit b46 0) + (atBit b56 1)) <<< 1) + ((0 + (atBit b47 0) + (atBit b57 1) + (atBit b67 2)) <<< 3)) <<< 0))
  let z2 := d2.word (0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0))
    ((0 + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 0) + ((0 + (atBit b03 0) + (atBit b13 1)) <<< 2) + ((0 + (atBit b04 0) + (atBit b14 1)) <<< 4)) + ((0 + ((0) <<< 0) + ((0 + (atBit b23 0)) <<< 0) + ((0 + (atBit b24 0) + (atBit b34 1)) <<< 1)) <<< 6))
    ((0 + ((0 + (atBit b05 0) + (atBit b15 1)) <<< 0) + ((0 + (atBit b06 0) + (atBit b16 1)) <<< 2) + ((0 + (atBit b07 0) + (atBit b17 1)) <<< 4)) + ((0 + ((0) <<< 0) + ((0 + (atBit b56 0)) <<< 0) + ((0 + (atBit b57 0) + (atBit b67 1)) <<< 1)) <<< 6))
  let z4 := d4.word (0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 1) + ((0 + (atBit b03 0) + (atBit b13 1) + (atBit b23 2)) <<< 3))
    ((0 + ((0 + (atBit b04 0) + (atBit b14 1) + (atBit b24 2) + (atBit b34 3)) <<< 0) + ((0 + (atBit b05 0) + (atBit b15 1) + (atBit b25 2) + (atBit b35 3)) <<< 4)) + ((0 + ((0) <<< 0) + ((0 + (atBit b45 0)) <<< 0)) <<< 8))
    ((0 + ((0 + (atBit b06 0) + (atBit b16 1) + (atBit b26 2) + (atBit b36 3)) <<< 0) + ((0 + (atBit b07 0) + (atBit b17 1) + (atBit b27 2) + (atBit b37 3)) <<< 4)) + ((0 + ((0) <<< 0) + ((0 + (atBit b67 0)) <<< 0)) <<< 8))
  let z6 := d6.word (0 + ((0) <<< 0) + ((0 + (atBit b01 0)) <<< 0) + ((0 + (atBit b02 0) + (atBit b12 1)) <<< 1) + ((0 + (atBit b03 0) + (atBit b13 1) + (atBit b23 2)) <<< 3) + ((0 + (atBit b04 0) + (atBit b14 1) + (atBit b24 2) + (atBit b34 3)) <<< 6) + ((0 + (atBit b05 0) + (atBit b15 1) + (atBit b25 2) + (atBit b35 3) + (atBit b45 4)) <<< 10))
    ((0 + ((0 + (atBit b06 0) + (atBit b16 1) + (atBit b26 2) + (atBit b36 3) + (atBit b46 4) + (atBit b56 5)) <<< 0)) + ((0 + ((0) <<< 0)) <<< 6))
    ((0 + ((0 + (atBit b07 0) + (atBit b17 1) + (atBit b27 2) + (atBit b37 3) + (atBit b47 4) + (atBit b57 5)) <<< 0)) + ((0 + ((0) <<< 0)) <<< 6))
  z0 + z2 + z4 + z6

theorem atom_eq (d0 d2 d4 d6 : Deck) (g i : Nat) :
    atom d0 d2 d4 d6 g i =
      cost 0 4 d0 g i + cost 2 3 d2 g i + cost 4 2 d4 g i + cost 6 1 d6 g i := by
  simp only [cost,observed]
  rfl

theorem compressed (ds : List Nat) (d0 d2 d4 d6 : Deck) (g : Nat) :
    aggregate ds (atom d0 d2 d4 d6 g) = merge ds d0 d2 d4 d6 g := by
  simp only [aggregate_eq,merge]
  induction ds with
  | nil => simp
  | cons i ds ih =>
    simp only [List.map_cons,List.sum_cons,ih,atom_eq]
    omega

def fast (b : Book) (ds : List Nat) (d0 d2 d4 d6 : Deck) (z : Array Nat)
    (i n : Nat) : Bool :=
  each n fun j => aggregate ds (atom d0 d2 d4 d6 (b.get (i+j))) == atHost z (i+j)

theorem fast_sound {b : Book} {ds : List Nat} {d0 d2 d4 d6 : Deck}
    {z : Array Nat} {i n : Nat} (h : fast b ds d0 d2 d4 d6 z i n = true) :
    checkHosts b ds d0 d2 d4 d6 z i n = true := by
  simpa only [fast,compressed,checkHosts] using h

end L128.Bound23.Even
#print axioms L128.Bound23.Even.atom_eq
#print axioms L128.Bound23.Even.fast_sound
