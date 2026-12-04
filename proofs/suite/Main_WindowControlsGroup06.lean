import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control06 : Record := ⟨R3WindowData.row6,(867/43264),#[0,0,0,0,(1/104),(17/208),(17/208),(17/208),0,(17/208),(17/208),0,(17/208),0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control07 : Record := ⟨R3WindowData.row7,(1083/53824),#[(1/116),0,0,0,0,0,0,(19/232),(19/232),0,(19/232),(19/232),(19/232),(19/232),0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control08 : Record := ⟨R3WindowData.row8,(33426250009693750000/1637666666859333333339),#[(1/2890000000170),(1/170),(1/2890000000170),(1/170),(1/2890000000170),(11/1926666666780),(33/340),(11/1926666666780),(33/340),(5666666621/1926666666780),(11/1926666666780),(33/340),(33/340),(11/1926666666780),(33/340)],#[],true⟩
def group06 : List Record := [control06,control07,control08]
theorem verifies06 : group06.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies06
end SparseHalfSuite.CriticalControls
