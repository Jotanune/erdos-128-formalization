import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control30 : Record := ⟨R3WindowData.row30,(1/50),#[0,0,0,(1/20),0,(1/20),(1/20),(1/20),(1/20),0,(1/20),0,(1/20),0,(1/20),(1/20),0,(1/20)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control31 : Record := ⟨R3WindowData.row31,(1/162),#[0,0,0,(1/18),(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control32 : Record := ⟨R3WindowData.row32,(1/162),#[0,(1/18),(1/18),0,0,(1/18),0,(1/18),0,(1/18),0,0,0,(1/18),(1/18),0,(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control33 : Record := ⟨R3WindowData.row33,(4995462644168551/360000000000000000),#[0,0,(1/18),0,0,(1/18),0,(1/18),0,(1/18),(93609679/1800000000),0,(1/18),0,(1/18),(106390321/3600000000),(1/18),(106390321/3600000000)],#[],true⟩
def group30 : List Record := [control30,control31,control32,control33]
theorem verifies30 : group30.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies30
end SparseHalfSuite.CriticalControls
