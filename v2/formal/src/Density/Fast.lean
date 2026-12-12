import Density.Permutation

/-! A single read of each encoded edge. The equality with the literal
mathematical fee is definitional, including both optional lookup failures. -/
namespace L128.Density
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def compact (d : Kit) (g i : ℕ) : Option ℤ :=
  let p0:=Host.atPos i 0
  let p1:=Host.atPos i 1
  let p2:=Host.atPos i 2
  let p3:=Host.atPos i 3
  let p4:=Host.atPos i 4
  let p5:=Host.atPos i 5
  let p6:=Host.atPos i 6
  let p7:=Host.atPos i 7
  let b01:=Host.edge g p0 p1
  let b02:=Host.edge g p0 p2
  let b03:=Host.edge g p0 p3
  let b04:=Host.edge g p0 p4
  let b05:=Host.edge g p0 p5
  let b06:=Host.edge g p0 p6
  let b07:=Host.edge g p0 p7
  let b12:=Host.edge g p1 p2
  let b13:=Host.edge g p1 p3
  let b14:=Host.edge g p1 p4
  let b15:=Host.edge g p1 p5
  let b16:=Host.edge g p1 p6
  let b17:=Host.edge g p1 p7
  let b23:=Host.edge g p2 p3
  let b24:=Host.edge g p2 p4
  let b25:=Host.edge g p2 p5
  let b26:=Host.edge g p2 p6
  let b27:=Host.edge g p2 p7
  let b34:=Host.edge g p3 p4
  let b35:=Host.edge g p3 p5
  let b36:=Host.edge g p3 p6
  let b37:=Host.edge g p3 p7
  let b45:=Host.edge g p4 p5
  let b46:=Host.edge g p4 p6
  let b47:=Host.edge g p4 p7
  let b56:=Host.edge g p5 p6
  let b57:=Host.edge g p5 p7
  let b67:=Host.edge g p6 p7
  let r0:=0
  let z0:=d.d0.word r0 (digit (b01) 0 + digit (b02) 1 + digit (b03) 2 + digit (b12) 3 +  digit (b13) 4 + digit (b23) 5) (digit (b45) 0 + digit (b46) 1 + digit (b47) 2 + digit (b56) 3 +  digit (b57) 4 + digit (b67) 5)
  let r2:=digit (b01) 0
  let z2:=d.d2.word r2 (digit (b02) 0 + digit (b12) 1 + digit (b03) 2 + digit (b13) 3 +  digit (b04) 4 + digit (b14) 5 + digit (b23) 6 + digit (b24) 7 +  digit (b34) 8) (digit (b05) 0 + digit (b15) 1 + digit (b06) 2 + digit (b16) 3 +  digit (b07) 4 + digit (b17) 5 + digit (b56) 6 + digit (b57) 7 +  digit (b67) 8)
  let r4:=digit (b01) 0 + digit (b02) 1 + digit (b03) 2 + digit (b12) 3 +  digit (b13) 4 + digit (b23) 5
  let z4:=d.d4.word r4 (digit (b04) 0 + digit (b14) 1 + digit (b24) 2 + digit (b34) 3 +  digit (b05) 4 + digit (b15) 5 + digit (b25) 6 + digit (b35) 7 +  digit (b45) 8) (digit (b06) 0 + digit (b16) 1 + digit (b26) 2 + digit (b36) 3 +  digit (b07) 4 + digit (b17) 5 + digit (b27) 6 + digit (b37) 7 +  digit (b67) 8)
  let m44:=digit (b04) 0 + digit (b14) 1 + digit (b24) 2 + digit (b34) 3
  let m45:=digit (b05) 0 + digit (b15) 1 + digit (b25) 2 + digit (b35) 3
  let m46:=digit (b06) 0 + digit (b16) 1 + digit (b26) 2 + digit (b36) 3
  let m47:=digit (b07) 0 + digit (b17) 1 + digit (b27) 2 + digit (b37) 3
  let r6:=digit (b01) 0 + digit (b02) 1 + digit (b03) 2 + digit (b04) 3 +  digit (b05) 4 + digit (b12) 5 + digit (b13) 6 + digit (b14) 7 +  digit (b15) 8 + digit (b23) 9 + digit (b24) 10 + digit (b25) 11 +  digit (b34) 12 + digit (b35) 13 + digit (b45) 14
  let z6:=d.d6.word r6 (digit (b06) 0 + digit (b16) 1 + digit (b26) 2 + digit (b36) 3 +  digit (b46) 4 + digit (b56) 5) (digit (b07) 0 + digit (b17) 1 + digit (b27) 2 + digit (b37) 3 +  digit (b47) 4 + digit (b57) 5)
  let m66:=digit (b06) 0 + digit (b16) 1 + digit (b26) 2 + digit (b36) 3 +  digit (b46) 4 + digit (b56) 5
  let m67:=digit (b07) 0 + digit (b17) 1 + digit (b27) 2 + digit (b37) 3 +  digit (b47) 4 + digit (b57) 5
  let a:=d.s4.fetch r4 ⟨b45,m44,m45⟩ ⟨false,m46,m47⟩
  let c:=d.s6.fetch r6 ⟨b67,m66,m67⟩ Tile.empty
  do return z0+z2+z4+z6+(←a)+(←c)

theorem compact_eq (d : Kit) (g i : ℕ) : compact d g i=d.fetch (positions g i) := by
  rfl

end L128.Density
#print axioms L128.Density.compact_eq
