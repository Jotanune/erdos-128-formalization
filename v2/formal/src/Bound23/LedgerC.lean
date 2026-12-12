import Bound23.Terms.C0000
import Bound23.Terms.C0100
import Bound23.Terms.C0200
import Bound23.Terms.C0300
import Bound23.CheckPanel
import Bound23.Central
namespace L128.Bound23.Lanes.LedgerC
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := ((C0000.entries ++ C0100.entries) ++ (C0200.entries ++ C0300.entries))
def total : ℕ := ((C0000.total + C0100.total) + (C0200.total + C0300.total))
theorem summed : Verified 820 340 total entries := (Verified.append (Verified.append C0000.ok C0100.ok) (Verified.append C0200.ok C0300.ok))
theorem check : comparison Central.slab 820 340 total = true := by decide +kernel
theorem exact : Tallied Central.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerC
#print axioms L128.Bound23.Lanes.LedgerC.summed
#print axioms L128.Bound23.Lanes.LedgerC.exact
