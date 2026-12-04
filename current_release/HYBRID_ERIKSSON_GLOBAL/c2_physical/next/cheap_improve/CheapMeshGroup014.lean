import CheapMeshVerify
namespace CheapDiscount.Mesh.Computed
open CheapDiscount.Mesh
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem leaf224 : (⟨⟨(653/1600),(327/800)⟩,⟨0,1⟩⟩:Box).closed := Box.certified _ (⟨(13/20),(31821/500000000),(20156273/500000000),(372489/1000000000),(28959/125000000),(28159/200000000),(20564033/125000000),(4091029/250000000),(386920849/1000000000)⟩:cert) (by decide +kernel)
theorem leaf225 : (⟨⟨(327/800),(41/100)⟩,⟨0,1⟩⟩:Box).closed := Box.certified _ (⟨(7/50),(130509/1000000000),(57920619/1000000000),(758721/1000000000),(819/3906250),(41137/200000000),(86112837/500000000),(12038763/500000000),(381275469/1000000000)⟩:cert) (by decide +kernel)
#print axioms leaf224
end CheapDiscount.Mesh.Computed
