import HCReceiversAt0N4
import HCReceiversAt4N4
import HCReceiversAt8N4
import HCReceiversAt12N4
import HCReceiversAt16N4
import HCReceiversAt20N4
import HCReceiversAt24N4
import HCReceiversAt28N4
import HCReceiversAt32N4
import HCReceiversAt36N2
import CoverageGlue
namespace HybridFiniteLift.HC
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private theorem mergeReceivers0_8 : ∀ j : Fin 8, (fun i : Nat => checkedEdges i ∧ receive i = true) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 0 4 4 okHCReceiversAt0N4 okHCReceiversAt4N4
private theorem mergeReceivers12_8 : ∀ j : Fin 8, (fun i : Nat => checkedEdges i ∧ receive i = true) (12+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 12 4 4 okHCReceiversAt12N4 okHCReceiversAt16N4
private theorem mergeReceivers8_12 : ∀ j : Fin 12, (fun i : Nat => checkedEdges i ∧ receive i = true) (8+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 8 4 8 okHCReceiversAt8N4 mergeReceivers12_8
private theorem mergeReceivers0_20 : ∀ j : Fin 20, (fun i : Nat => checkedEdges i ∧ receive i = true) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 0 8 12 mergeReceivers0_8 mergeReceivers8_12
private theorem mergeReceivers20_8 : ∀ j : Fin 8, (fun i : Nat => checkedEdges i ∧ receive i = true) (20+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 20 4 4 okHCReceiversAt20N4 okHCReceiversAt24N4
private theorem mergeReceivers32_6 : ∀ j : Fin 6, (fun i : Nat => checkedEdges i ∧ receive i = true) (32+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 32 4 2 okHCReceiversAt32N4 okHCReceiversAt36N2
private theorem mergeReceivers28_10 : ∀ j : Fin 10, (fun i : Nat => checkedEdges i ∧ receive i = true) (28+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 28 4 6 okHCReceiversAt28N4 mergeReceivers32_6
private theorem mergeReceivers20_18 : ∀ j : Fin 18, (fun i : Nat => checkedEdges i ∧ receive i = true) (20+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 20 8 10 mergeReceivers20_8 mergeReceivers28_10
private theorem mergeReceivers0_38 : ∀ j : Fin 38, (fun i : Nat => checkedEdges i ∧ receive i = true) (0+j.val) := Catalogue.joinRange (P := fun i : Nat => checkedEdges i ∧ receive i = true) 0 20 18 mergeReceivers0_20 mergeReceivers20_18
theorem allReceiverTables (r : Fin 38) : checkedEdges r.val ∧ receive r.val = true := by
  simpa only [Nat.zero_add] using mergeReceivers0_38 r
theorem allReceivers (k : Fin 38) (q : Recipe) (hq : q∈actual) : matchBook k.val q := received _ (allReceiverTables k).1 (allReceiverTables k).2 q hq
end HybridFiniteLift.HC
#print axioms HybridFiniteLift.HC.allReceivers
