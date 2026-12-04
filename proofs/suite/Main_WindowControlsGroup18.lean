import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control18 : Record := ⟨R3WindowData.row18,(1/162),#[(1/18),0,0,(1/18),(1/18),0,(1/18),0,(1/18),0,(1/18),(1/18),0,0,(1/18),0,0,(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control19 : Record := ⟨R3WindowData.row19,(1549/162000),#[(1/18),0,0,(1/18),(1/18),0,0,0,(1/18),0,(1/18),0,0,(1/18),0,(1/18),(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(1/18),0,0],false⟩
def control20 : Record := ⟨R3WindowData.row20,(1549/162000),#[0,(1/18),0,0,0,(1/18),0,(1/18),0,(1/18),0,0,(1/18),0,(1/18),(1/18),(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(1/18),0],false⟩
def control21 : Record := ⟨R3WindowData.row21,(1/81),#[0,(1/18),(1/18),0,0,(1/18),0,(1/18),0,0,(1/18),(1/18),0,(1/18),0,(1/18),(1/18),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def group18 : List Record := [control18,control19,control20,control21]
theorem verifies18 : group18.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies18
end SparseHalfSuite.CriticalControls
