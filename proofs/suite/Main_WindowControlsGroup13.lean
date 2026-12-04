import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control13 : Record := ⟨R3WindowData.row13,(8639/364500),#[0,0,0,0,0,0,0,(5/108),(5/108),(1/18),(5/108),(1/18),(1/18),(5/108),0,(1/18),(5/108),(5/108)],#[0,0,0,0,0,0,0,0,0,(1/18),0,(1/18),(1/18),0,0,(1/18),0,0],false⟩
def group13 : List Record := [control13]
theorem verifies13 : group13.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies13
end SparseHalfSuite.CriticalControls
