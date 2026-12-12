import Bound23.Terms.B0000
import Bound23.Terms.B0100
import Bound23.Terms.B0200
import Bound23.Terms.B0300
import Bound23.Terms.B0400
import Bound23.Terms.B0500
import Bound23.Terms.B0600
import Bound23.Terms.B0700
import Bound23.Terms.B0800
import Bound23.Terms.B0900
import Bound23.Terms.B1000
import Bound23.Terms.B1100
import Bound23.Terms.B1200
import Bound23.Terms.B1300
import Bound23.Terms.B1400
import Bound23.Terms.B1500
import Bound23.Terms.B1600
import Bound23.Terms.B1700
import Bound23.Terms.B1800
import Bound23.Terms.B1900
import Bound23.Terms.B2000
import Bound23.Terms.B2100
import Bound23.Terms.B2200
import Bound23.Terms.B2300
import Bound23.Terms.B2400
import Bound23.Terms.B2500
import Bound23.Terms.B2600
import Bound23.Terms.B2700
import Bound23.Terms.B2800
import Bound23.Terms.B2900
import Bound23.Terms.B3000
import Bound23.Terms.B3100
import Bound23.Terms.B3200
import Bound23.Terms.B3300
import Bound23.Terms.B3400
import Bound23.Terms.B3500
import Bound23.CheckPanel
import Bound23.West
namespace L128.Bound23.Lanes.LedgerB
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := (((((B0000.entries ++ B0100.entries) ++ (B0200.entries ++ B0300.entries)) ++ ((B0400.entries ++ B0500.entries) ++ (B0600.entries ++ (B0700.entries ++ B0800.entries)))) ++ (((B0900.entries ++ B1000.entries) ++ (B1100.entries ++ B1200.entries)) ++ ((B1300.entries ++ B1400.entries) ++ (B1500.entries ++ (B1600.entries ++ B1700.entries))))) ++ ((((B1800.entries ++ B1900.entries) ++ (B2000.entries ++ B2100.entries)) ++ ((B2200.entries ++ B2300.entries) ++ (B2400.entries ++ (B2500.entries ++ B2600.entries)))) ++ (((B2700.entries ++ B2800.entries) ++ (B2900.entries ++ B3000.entries)) ++ ((B3100.entries ++ B3200.entries) ++ (B3300.entries ++ (B3400.entries ++ B3500.entries))))))
def total : ℕ := (((((B0000.total + B0100.total) + (B0200.total + B0300.total)) + ((B0400.total + B0500.total) + (B0600.total + (B0700.total + B0800.total)))) + (((B0900.total + B1000.total) + (B1100.total + B1200.total)) + ((B1300.total + B1400.total) + (B1500.total + (B1600.total + B1700.total))))) + ((((B1800.total + B1900.total) + (B2000.total + B2100.total)) + ((B2200.total + B2300.total) + (B2400.total + (B2500.total + B2600.total)))) + (((B2700.total + B2800.total) + (B2900.total + B3000.total)) + ((B3100.total + B3200.total) + (B3300.total + (B3400.total + B3500.total))))))
theorem summed : Verified 1230 3531 total entries := (Verified.append (Verified.append (Verified.append (Verified.append (Verified.append B0000.ok B0100.ok) (Verified.append B0200.ok B0300.ok)) (Verified.append (Verified.append B0400.ok B0500.ok) (Verified.append B0600.ok (Verified.append B0700.ok B0800.ok)))) (Verified.append (Verified.append (Verified.append B0900.ok B1000.ok) (Verified.append B1100.ok B1200.ok)) (Verified.append (Verified.append B1300.ok B1400.ok) (Verified.append B1500.ok (Verified.append B1600.ok B1700.ok))))) (Verified.append (Verified.append (Verified.append (Verified.append B1800.ok B1900.ok) (Verified.append B2000.ok B2100.ok)) (Verified.append (Verified.append B2200.ok B2300.ok) (Verified.append B2400.ok (Verified.append B2500.ok B2600.ok)))) (Verified.append (Verified.append (Verified.append B2700.ok B2800.ok) (Verified.append B2900.ok B3000.ok)) (Verified.append (Verified.append B3100.ok B3200.ok) (Verified.append B3300.ok (Verified.append B3400.ok B3500.ok))))))
theorem check : comparison West.slab 1230 3531 total = true := by decide +kernel
theorem exact : Tallied West.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerB
#print axioms L128.Bound23.Lanes.LedgerB.summed
#print axioms L128.Bound23.Lanes.LedgerB.exact
