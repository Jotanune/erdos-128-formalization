import Bound23.Reader
namespace L128.Bound23.Quotes3672
set_option maxHeartbeats 0
set_option maxRecDepth 36000
set_option Elab.async false
def rules : List Rule := ruleData% "data/quotes/Quotes3672.bin"
theorem size : rules.length = 58 := by decide +kernel
theorem checked : rules.all Rule.test = true := by decide +kernel
end L128.Bound23.Quotes3672
#print axioms L128.Bound23.Quotes3672.checked
