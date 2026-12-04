import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control00 : Record := ⟨R3WindowData.row0,(5/242),#[0,0,(1/11),(1/11),0,(1/11),(1/22),(1/11),(1/11),0],#[],false⟩
def control01 : Record := ⟨R3WindowData.row1,(1/64),#[(1/16),0,0,(1/16),0,(1/16),(1/16),0,0,(1/16),(1/16),0,(1/16),0,0,(1/16)],#[],false⟩
def control02 : Record := ⟨R3WindowData.row2,(25/1176),#[(1/14),0,0,0,0,0,0,(1/14),0,(5/84),(5/84),(5/84),(5/84),(5/84),(5/84),0],#[],false⟩
def group00 : List Record := [control00,control01,control02]
theorem verifies00 : group00.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies00
end SparseHalfSuite.CriticalControls
