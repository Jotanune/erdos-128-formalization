import Bound23.Terms.D0000
import Bound23.Terms.D0100
import Bound23.Terms.D0200
import Bound23.Terms.D0300
import Bound23.Terms.D0400
import Bound23.Terms.D0500
import Bound23.Terms.D0600
import Bound23.Terms.D0700
import Bound23.Terms.D0800
import Bound23.Terms.D0900
import Bound23.Terms.D1000
import Bound23.Terms.D1100
import Bound23.Terms.D1200
import Bound23.Terms.D1300
import Bound23.Terms.D1400
import Bound23.Terms.D1500
import Bound23.Terms.D1600
import Bound23.Terms.D1700
import Bound23.Terms.D1800
import Bound23.Terms.D1900
import Bound23.Terms.D2000
import Bound23.CheckPanel
import Bound23.UpperA
namespace L128.Bound23.Lanes.LedgerD
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := ((((D0000.entries ++ D0100.entries) ++ (D0200.entries ++ (D0300.entries ++ D0400.entries))) ++ ((D0500.entries ++ D0600.entries) ++ (D0700.entries ++ (D0800.entries ++ D0900.entries)))) ++ (((D1000.entries ++ D1100.entries) ++ (D1200.entries ++ (D1300.entries ++ D1400.entries))) ++ ((D1500.entries ++ (D1600.entries ++ D1700.entries)) ++ (D1800.entries ++ (D1900.entries ++ D2000.entries)))))
def total : ℕ := ((((D0000.total + D0100.total) + (D0200.total + (D0300.total + D0400.total))) + ((D0500.total + D0600.total) + (D0700.total + (D0800.total + D0900.total)))) + (((D1000.total + D1100.total) + (D1200.total + (D1300.total + D1400.total))) + ((D1500.total + (D1600.total + D1700.total)) + (D1800.total + (D1900.total + D2000.total)))))
theorem summed : Verified 820 2069 total entries := (Verified.append (Verified.append (Verified.append (Verified.append D0000.ok D0100.ok) (Verified.append D0200.ok (Verified.append D0300.ok D0400.ok))) (Verified.append (Verified.append D0500.ok D0600.ok) (Verified.append D0700.ok (Verified.append D0800.ok D0900.ok)))) (Verified.append (Verified.append (Verified.append D1000.ok D1100.ok) (Verified.append D1200.ok (Verified.append D1300.ok D1400.ok))) (Verified.append (Verified.append D1500.ok (Verified.append D1600.ok D1700.ok)) (Verified.append D1800.ok (Verified.append D1900.ok D2000.ok)))))
theorem check : comparison UpperA.slab 820 2069 total = true := by decide +kernel
theorem exact : Tallied UpperA.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerD
#print axioms L128.Bound23.Lanes.LedgerD.summed
#print axioms L128.Bound23.Lanes.LedgerD.exact
