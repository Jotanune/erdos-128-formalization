import Main_RepairedCoverA
import Main_RepairedCoverB
import Main_RepairedCoverC
import Main_RepairedCoverD
import Main_RepairedCoverE
import Main_RepairedCoverF
namespace SparseHalfSuite.RepairedPhysical
open SpectralReplay
theorem cover_join (l m h : ℤ) (k : ℕ) (mid : (l+h)/2=m)
    (left : R4.cover graph boxes l m k=true) (right : R4.cover graph boxes m h k=true) :
    R4.cover graph boxes l h (k+1)=true := by
  change (_ || (R4.cover graph boxes l ((l+h)/2) k && R4.cover graph boxes ((l+h)/2) h k))=true
  rw [mid,left,right];simp
theorem scale_data : R4.cover graph boxes 0 (8*unitScale) 20=true := by
  exact cover_join _ _ _ _ (by decide) (cover_join _ _ _ _ (by decide) (cover_join _ _ _ _ (by decide)
    (cover_join _ _ _ _ (by decide) (cover_join _ _ _ _ (by decide) scale_a scale_b) scale_c) scale_d) scale_e) scale_f
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.cover_join
#print axioms SparseHalfSuite.RepairedPhysical.scale_data
