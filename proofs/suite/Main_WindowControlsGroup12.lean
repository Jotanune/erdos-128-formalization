import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control12 : Record := ⟨R3WindowData.row12,(468062765044374403/29160000032400000009),#[(649837747/32400000018),(1/32400000018),(250162250/16200000009),(649837747/32400000018),(1/18),(1/32400000018),(1/18),(1/32400000018),(1/18),(1/18),(1/32400000018),(1/18),(1/32400000018),(1/18),(1/32400000018),(1/18),(1/32400000018),(1/18)],#[],true⟩
def group12 : List Record := [control12]
theorem verifies12 : group12.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies12
end SparseHalfSuite.CriticalControls
