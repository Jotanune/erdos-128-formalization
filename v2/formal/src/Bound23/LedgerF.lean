import Bound23.Terms.F0000
import Bound23.Terms.F0100
import Bound23.Terms.F0200
import Bound23.Terms.F0300
import Bound23.Terms.F0400
import Bound23.Terms.F0500
import Bound23.Terms.F0600
import Bound23.Terms.F0700
import Bound23.Terms.F0800
import Bound23.Terms.F0900
import Bound23.Terms.F1000
import Bound23.Terms.F1100
import Bound23.Terms.F1200
import Bound23.Terms.F1300
import Bound23.Terms.F1400
import Bound23.Terms.F1500
import Bound23.Terms.F1600
import Bound23.CheckPanel
import Bound23.Tail
namespace L128.Bound23.Lanes.LedgerF
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := ((((F0000.entries ++ F0100.entries) ++ (F0200.entries ++ F0300.entries)) ++ ((F0400.entries ++ F0500.entries) ++ (F0600.entries ++ F0700.entries))) ++ (((F0800.entries ++ F0900.entries) ++ (F1000.entries ++ F1100.entries)) ++ ((F1200.entries ++ F1300.entries) ++ (F1400.entries ++ (F1500.entries ++ F1600.entries)))))
def total : ℕ := ((((F0000.total + F0100.total) + (F0200.total + F0300.total)) + ((F0400.total + F0500.total) + (F0600.total + F0700.total))) + (((F0800.total + F0900.total) + (F1000.total + F1100.total)) + ((F1200.total + F1300.total) + (F1400.total + (F1500.total + F1600.total)))))
theorem summed : Verified 820 1634 total entries := (Verified.append (Verified.append (Verified.append (Verified.append F0000.ok F0100.ok) (Verified.append F0200.ok F0300.ok)) (Verified.append (Verified.append F0400.ok F0500.ok) (Verified.append F0600.ok F0700.ok))) (Verified.append (Verified.append (Verified.append F0800.ok F0900.ok) (Verified.append F1000.ok F1100.ok)) (Verified.append (Verified.append F1200.ok F1300.ok) (Verified.append F1400.ok (Verified.append F1500.ok F1600.ok)))))
theorem check : comparison Tail.slab 820 1634 total = true := by decide +kernel
theorem exact : Tallied Tail.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerF
#print axioms L128.Bound23.Lanes.LedgerF.summed
#print axioms L128.Bound23.Lanes.LedgerF.exact
