import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control09 : Record := ⟨R3WindowData.row9,(17/720),#[(1/16),0,(1/16),(1/32),0,(1/24),0,(1/24),(1/48),0,(1/24),(1/24),0,(1/24),(1/48),0,(1/60),0,(1/60),(1/120),0,(1/96),(1/24)],#[],false⟩
def group09 : List Record := [control09]
theorem verifies09 : group09.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies09
end SparseHalfSuite.CriticalControls
