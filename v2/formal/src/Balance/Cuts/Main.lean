import Balance.Cuts.First
import Balance.Cuts.Second

namespace L128.Balance.Cuts
open Erdos128 Host.Plain

theorem all_hosts : Covered 0 107 :=
  join coveredFirst coveredSecond

theorem paid {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w)
    (hd : ∀ i, weightedDegree G w i ≤ 1/3) (hn : ¬Three G w) :
    0 ≤ ∑ j ∈ Finset.range book7.size,(Balance.plain tf).P w j*(costs j:ℝ) :=
  transfer all_hosts tf hw hd hn

end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.all_hosts
#print axioms L128.Balance.Cuts.paid
