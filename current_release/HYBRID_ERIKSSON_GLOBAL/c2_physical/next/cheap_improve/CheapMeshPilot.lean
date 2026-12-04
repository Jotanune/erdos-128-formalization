import CheapMeshVerify
namespace CheapDiscount.Mesh.Computed
open CheapDiscount.Mesh
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem leaf1 : (⟨⟨(25/64),(1251/3200)⟩,⟨0,1⟩⟩:Box).closed := Box.certified _ (⟨(7/100),(29197/250000000),(335481/6250000),(641823/500000000),(75323/250000000),(44333/200000000),(170333401/1000000000),(22185253/1000000000),(388850979/1000000000)⟩:cert) (by decide +kernel)
#print axioms leaf1
end CheapDiscount.Mesh.Computed

