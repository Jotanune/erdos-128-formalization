import HostData.Eight000
import HostData.Eight007
import HostData.Eight014
import HostData.Eight021
import HostData.Eight028
import HostData.Eight035
import HostData.Eight042
import HostData.Eight049
import HostData.Eight056
import HostData.Eight063
import HostData.Eight070
import HostData.Eight077
import HostData.Eight084
import HostData.Eight091
import HostData.Eight098
import HostData.Eight105
namespace L128.Host.Plain
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def hints8 : List Nat := batch0 ++ (batch7 ++ (batch14 ++ (batch21 ++ (batch28 ++ (batch35 ++ (batch42 ++ (batch49 ++ (batch56 ++ (batch63 ++ (batch70 ++ (batch77 ++ (batch84 ++ (batch91 ++ (batch98 ++ (batch105)))))))))))))))

theorem step8 : check false 7 book7 book8 hints8 = true := by
  rw [check, Bool.and_eq_true]
  exact ⟨by decide +kernel, rows_cat step_0 (rows_cat step_7 (rows_cat step_14 (rows_cat step_21 (rows_cat step_28 (rows_cat step_35 (rows_cat step_42 (rows_cat step_49 (rows_cat step_56 (rows_cat step_63 (rows_cat step_70 (rows_cat step_77 (rows_cat step_84 (rows_cat step_91 (rows_cat step_98 (step_105)))))))))))))))⟩

theorem cover8 : Covers false 8 book8 := advance cover7 step8
end L128.Host.Plain
#print axioms L128.Host.Plain.step8
#print axioms L128.Host.Plain.cover8
