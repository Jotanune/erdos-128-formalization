import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control11 : Record := ⟨R3WindowData.row11,(873402025/36941608804),#[(6000/96101),0,(6000/96101),(3000/96101),0,(4000/96101),0,(4000/96101),(2000/96101),0,(4000/96101),(4000/96101),0,(4000/96101),(2000/96101),0,(1600/96101),0,(1600/96101),(800/96101),0,(1000/96101),0,(2025/192202),(2025/192202),(2025/96101),(1/384404),0,(1/384404),0],#[],false⟩
def group11 : List Record := [control11]
theorem verifies11 : group11.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies11
end SparseHalfSuite.CriticalControls
