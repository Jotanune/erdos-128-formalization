import Bound23.Terms.A0000
import Bound23.Terms.A0100
import Bound23.Terms.A0200
import Bound23.Terms.A0300
import Bound23.Terms.A0400
import Bound23.Terms.A0500
import Bound23.Terms.A0600
import Bound23.Terms.A0700
import Bound23.Terms.A0800
import Bound23.Terms.A0900
import Bound23.Terms.A1000
import Bound23.Terms.A1100
import Bound23.Terms.A1200
import Bound23.Terms.A1300
import Bound23.Terms.A1400
import Bound23.Terms.A1500
import Bound23.Terms.A1600
import Bound23.Terms.A1700
import Bound23.Terms.A1800
import Bound23.Terms.A1900
import Bound23.Terms.A2000
import Bound23.Terms.A2100
import Bound23.Terms.A2200
import Bound23.Terms.A2300
import Bound23.Terms.A2400
import Bound23.Terms.A2500
import Bound23.Terms.A2600
import Bound23.Terms.A2700
import Bound23.Terms.A2800
import Bound23.Terms.A2900
import Bound23.Terms.A3000
import Bound23.Terms.A3100
import Bound23.Terms.A3200
import Bound23.Terms.A3300
import Bound23.Terms.A3400
import Bound23.Terms.A3500
import Bound23.Terms.A3600
import Bound23.CheckPanel
import Bound23.Lower
namespace L128.Bound23.Lanes.LedgerA
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
def entries : List Term := (((((A0000.entries ++ A0100.entries) ++ (A0200.entries ++ A0300.entries)) ++ ((A0400.entries ++ A0500.entries) ++ (A0600.entries ++ (A0700.entries ++ A0800.entries)))) ++ (((A0900.entries ++ A1000.entries) ++ (A1100.entries ++ A1200.entries)) ++ ((A1300.entries ++ A1400.entries) ++ (A1500.entries ++ (A1600.entries ++ A1700.entries))))) ++ ((((A1800.entries ++ A1900.entries) ++ (A2000.entries ++ A2100.entries)) ++ ((A2200.entries ++ A2300.entries) ++ (A2400.entries ++ (A2500.entries ++ A2600.entries)))) ++ (((A2700.entries ++ A2800.entries) ++ (A2900.entries ++ (A3000.entries ++ A3100.entries))) ++ ((A3200.entries ++ A3300.entries) ++ (A3400.entries ++ (A3500.entries ++ A3600.entries))))))
def total : ℕ := (((((A0000.total + A0100.total) + (A0200.total + A0300.total)) + ((A0400.total + A0500.total) + (A0600.total + (A0700.total + A0800.total)))) + (((A0900.total + A1000.total) + (A1100.total + A1200.total)) + ((A1300.total + A1400.total) + (A1500.total + (A1600.total + A1700.total))))) + ((((A1800.total + A1900.total) + (A2000.total + A2100.total)) + ((A2200.total + A2300.total) + (A2400.total + (A2500.total + A2600.total)))) + (((A2700.total + A2800.total) + (A2900.total + (A3000.total + A3100.total))) + ((A3200.total + A3300.total) + (A3400.total + (A3500.total + A3600.total))))))
theorem summed : Verified 1230 3689 total entries := (Verified.append (Verified.append (Verified.append (Verified.append (Verified.append A0000.ok A0100.ok) (Verified.append A0200.ok A0300.ok)) (Verified.append (Verified.append A0400.ok A0500.ok) (Verified.append A0600.ok (Verified.append A0700.ok A0800.ok)))) (Verified.append (Verified.append (Verified.append A0900.ok A1000.ok) (Verified.append A1100.ok A1200.ok)) (Verified.append (Verified.append A1300.ok A1400.ok) (Verified.append A1500.ok (Verified.append A1600.ok A1700.ok))))) (Verified.append (Verified.append (Verified.append (Verified.append A1800.ok A1900.ok) (Verified.append A2000.ok A2100.ok)) (Verified.append (Verified.append A2200.ok A2300.ok) (Verified.append A2400.ok (Verified.append A2500.ok A2600.ok)))) (Verified.append (Verified.append (Verified.append A2700.ok A2800.ok) (Verified.append A2900.ok (Verified.append A3000.ok A3100.ok))) (Verified.append (Verified.append A3200.ok A3300.ok) (Verified.append A3400.ok (Verified.append A3500.ok A3600.ok))))))
theorem check : comparison Lower.slab 1230 3689 total = true := by decide +kernel
theorem exact : Tallied Lower.slab entries := comparison_sound summed check
end L128.Bound23.Lanes.LedgerA
#print axioms L128.Bound23.Lanes.LedgerA.summed
#print axioms L128.Bound23.Lanes.LedgerA.exact
