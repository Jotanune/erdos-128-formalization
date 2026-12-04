import CheapMeshVerify
namespace CheapDiscount.Mesh.Computed
open CheapDiscount.Mesh
theorem reject_zero_variance : ¬(⟨(7/100),0,(335481/6250000),(641823/500000000),(75323/250000000),(44333/200000000),(170333401/1000000000),(22185253/1000000000),(388850979/1000000000)⟩:cert).check (⟨⟨(25/64),(1251/3200)⟩,⟨0,1⟩⟩:Box) := by decide +kernel
end CheapDiscount.Mesh.Computed
#print axioms CheapDiscount.Mesh.Computed.reject_zero_variance
