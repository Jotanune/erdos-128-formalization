import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control38 : Record := ⟨R3WindowData.row38,(1/162),#[(1/18),0,0,(1/18),(1/18),0,(1/18),0,(1/18),0,(1/18),0,0,(1/18),0,(1/18),0,(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control39 : Record := ⟨R3WindowData.row39,(1/81),#[0,(1/18),(1/18),0,0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control40 : Record := ⟨R3WindowData.row40,0,#[(1/2),0],#[0,0],false⟩
def control41 : Record := ⟨R3WindowData.row41,(49/3125),#[0,(2/25),(4/25),0,(4/25),(1/10),0],#[0,(2/25),(4/25),0,(4/25),0,0],false⟩
def group38 : List Record := [control38,control39,control40,control41]
theorem verifies38 : group38.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies38
end SparseHalfSuite.CriticalControls
