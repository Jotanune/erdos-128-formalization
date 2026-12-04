import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control10 : Record := ⟨R3WindowData.row10,(1099531904713/46218285993618),#[(335660/4807197),0,(335660/4807197),(167830/4807197),0,(188764/4807197),0,(188764/4807197),(94382/4807197),0,(37765/1068266),(124121/4807197),0,(124121/4807197),(124121/9614394),0,(41122/1602399),0,(41122/1602399),(20561/1602399),0,(249307/9614394),(175625/4807197),0,(160/534133),0,(80/534133),(160/534133)],#[],false⟩
def group10 : List Record := [control10]
theorem verifies10 : group10.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies10
end SparseHalfSuite.CriticalControls
