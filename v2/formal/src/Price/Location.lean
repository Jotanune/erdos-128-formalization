import Price.Store
namespace L128.Bound23.Price.BankData
open Host
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def layout : Layout := layoutData% "data/stats/order.bin"
theorem layout_ok : each 1017 (fun j => (lookup layout j).ok) = true := by native_decide
#print axioms layout_ok
end L128.Bound23.Price.BankData
