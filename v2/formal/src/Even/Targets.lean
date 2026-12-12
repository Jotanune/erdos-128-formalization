import Even.Binary
namespace L128.Bound23.Even
/-- Each column is the unscaled sum of the 48 Gram entries at one
Bernstein ordinate. The target is only data. Two proofs connect it to
the flag products and to the exact published summands, respectively. -/
def targets : Array Nat := targetData% "data/even/targets.bin"
end L128.Bound23.Even
