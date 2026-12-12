import Balance.Transfer
import Balance.Receipt
import Balance.Gram.Main
import Balance.Cuts.Main

/-! No partition theorem or sign hypothesis is imported. Both mass
splittings are over a finite vertex set with arbitrary real weights. -/
namespace L128.Balance
open Erdos128 L128.Universal L128.Universal.Fill Finset
noncomputable section
set_option warningAsError true
universe u

theorem three {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w) : Three G w := by
  by_cases hd : ∀ i, weightedDegree G w i ≤ 1/3
  · by_contra hn
    exact conflict tf hw (Gram.paid tf hw) (Cuts.paid tf hw hd hn)
  · push_neg at hd
    obtain ⟨i,hi⟩ := hd
    exact large_three tf hw hi.le

theorem partitions : Selection.Partitions.{u} := plug three

end
end L128.Balance
#check L128.Balance.two
#check L128.Balance.three
#check L128.Balance.partitions
#print axioms L128.Balance.two
#print axioms L128.Balance.three
#print axioms L128.Balance.partitions
