import Bound23.Terms.E0000
import Bound23.Terms.E0100
import Bound23.Terms.E0200
import Bound23.Terms.E0300
import Bound23.Terms.E0400
import Bound23.Terms.E0500
import Bound23.Terms.E0600
import Bound23.Terms.E0700
import Bound23.Terms.E0800
import Bound23.Terms.E0900
import Bound23.Terms.E1000
import Bound23.Terms.E1100
import Bound23.Terms.E1200
import Bound23.Terms.E1300
import Bound23.Terms.E1400
import Bound23.Terms.E1500
import Bound23.Terms.E1600
import Bound23.Terms.E1700
import Bound23.CheckPanel
import Bound23.UpperB
namespace L128.Bound23.Lanes.LedgerE
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := ((((E0000.entries ++ E0100.entries) ++ (E0200.entries ++ E0300.entries)) ++ ((E0400.entries ++ E0500.entries) ++ (E0600.entries ++ (E0700.entries ++ E0800.entries)))) ++ (((E0900.entries ++ E1000.entries) ++ (E1100.entries ++ E1200.entries)) ++ ((E1300.entries ++ E1400.entries) ++ (E1500.entries ++ (E1600.entries ++ E1700.entries)))))
def total : ℕ := ((((E0000.total + E0100.total) + (E0200.total + E0300.total)) + ((E0400.total + E0500.total) + (E0600.total + (E0700.total + E0800.total)))) + (((E0900.total + E1000.total) + (E1100.total + E1200.total)) + ((E1300.total + E1400.total) + (E1500.total + (E1600.total + E1700.total)))))
theorem summed : Verified 820 1745 total entries := (Verified.append (Verified.append (Verified.append (Verified.append E0000.ok E0100.ok) (Verified.append E0200.ok E0300.ok)) (Verified.append (Verified.append E0400.ok E0500.ok) (Verified.append E0600.ok (Verified.append E0700.ok E0800.ok)))) (Verified.append (Verified.append (Verified.append E0900.ok E1000.ok) (Verified.append E1100.ok E1200.ok)) (Verified.append (Verified.append E1300.ok E1400.ok) (Verified.append E1500.ok (Verified.append E1600.ok E1700.ok)))))
theorem check : comparison UpperB.slab 820 1745 total = true := by decide +kernel
theorem exact : Tallied UpperB.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerE
#print axioms L128.Bound23.Lanes.LedgerE.summed
#print axioms L128.Bound23.Lanes.LedgerE.exact
