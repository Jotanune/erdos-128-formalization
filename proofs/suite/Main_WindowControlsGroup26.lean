import Main_WindowControlsBridge
namespace SparseHalfSuite.CriticalControls
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def control26 : Record := ⟨R3WindowData.row26,(3/400),#[0,(1/20),0,(1/20),0,(1/20),0,(1/20),0,0,(1/20),(1/20),0,(1/20),0,(1/20),(1/20),(1/20)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control27 : Record := ⟨R3WindowData.row27,(164591591241529799/9814482208650067248),#[(25000000/452181799),(182527237/3617454392),0,(25000000/452181799),(15623424/452181799),0,0,0,(31913111/904363598),0,(25000000/452181799),0,0,(95516443/1808727196),(182527237/3617454392),(25000000/452181799),0,(25000000/452181799)],#[],false⟩
def control28 : Record := ⟨R3WindowData.row28,(1/162),#[(1/18),0,0,(1/18),0,0,(1/18),0,(1/18),0,0,0,(1/18),0,(1/18),(1/18),(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def control29 : Record := ⟨R3WindowData.row29,(5/324),#[0,0,(1/18),0,0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),0,(1/18),(1/18),(1/18)],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],false⟩
def group26 : List Record := [control26,control27,control28,control29]
theorem verifies26 : group26.all validRecord=true := by decide +kernel
#print axioms SparseHalfSuite.CriticalControls.verifies26
end SparseHalfSuite.CriticalControls
