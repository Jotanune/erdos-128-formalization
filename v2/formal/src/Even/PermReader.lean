import Verify.Permutations
import Bound23.TermReader

namespace L128.Bound23.Even
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

/-- Literal natural blocks. No computational assumption about the file is used. -/
elab "permsData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  unless bytes.size == 40320*8 do throwError "Incomplete set of 8-permutations"
  let mut pieces := #[]
  for k in [:160] do
    let x := wordAt bytes (2016*k) 2016 18
    pieces := pieces.push (mkRawNatLit x)
  return listOf ``Nat pieces

def unpack (n a : Nat) : List Nat :=
  (List.range n).map (fun i => (a >>> (64*i)) % 18446744073709551616)
end L128.Bound23.Even
