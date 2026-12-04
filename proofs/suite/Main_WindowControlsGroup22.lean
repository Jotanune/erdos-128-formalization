import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control22 : Record := ⟨R3WindowData.row22,(1/108),#[(1/18),0,0,(1/18),(1/18),0,(1/18),0,(1/18),0,0,0,(1/18),(1/18),0,(1/18),0,(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control23 : Record := ⟨R3WindowData.row23,(1/108),#[0,0,(1/18),0,0,(1/18),0,(1/18),0,0,(1/18),(1/18),0,(1/18),(1/18),0,(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control24 : Record := ⟨R3WindowData.row24,(1/100),#[0,(1/20),(1/20),0,0,(1/20),0,(1/20),0,0,(1/20),0,(1/20),(1/20),0,(1/20),(1/20),(1/20)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control25 : Record := ⟨R3WindowData.row25,(7/400),#[0,0,(1/20),0,0,(1/20),0,(1/20),0,(1/20),(1/20),(1/20),0,(1/20),(1/20),0,(1/20),(1/20)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def group22 : List Record := [control22,control23,control24,control25]
theorem verifies22 : group22.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies22
end SparseHalfSuite.CriticalControls
