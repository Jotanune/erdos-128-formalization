import Inertia_CoverPart00
import Inertia_CoverPart01
import Inertia_CoverPart02
import Inertia_CoverPart03
import Inertia_CoverPart04
import Inertia_CoverPart05
import Inertia_CoverPart06
import Inertia_CoverPart07
import Inertia_CoverPart08
import Inertia_CoverPart09
namespace SparseHalfSuite.PieceCover
theorem exact_cover : Receipt root 283 58 :=
  (@Receipt.splitU ⟨180224,229376,0,360448,0,360448⟩ 180224 161 0 122 58
  (@Receipt.splitV ⟨180224,229376,0,180224,0,360448⟩ 180224 137 0 24 0
  (@Receipt.splitU ⟨180224,229376,0,180224,0,180224⟩ 90112 21 0 116 0
  subdivision_0
  (@Receipt.splitV ⟨180224,229376,90112,180224,0,180224⟩ 90112 12 0 104 0
  subdivision_1
  (@Receipt.splitU ⟨180224,229376,90112,180224,90112,180224⟩ 135168 29 0 75 0
  subdivision_2
  (@Receipt.splitV ⟨180224,229376,135168,180224,90112,180224⟩ 135168 17 0 58 0
  subdivision_3
  subdivision_4))))
  subdivision_5)
  (@Receipt.splitV ⟨180224,229376,180224,360448,0,360448⟩ 180224 37 9 85 49
  subdivision_6
  (@Receipt.splitU ⟨180224,229376,180224,360448,180224,360448⟩ 270336 50 5 35 44
  subdivision_7
  (@Receipt.splitV ⟨180224,229376,270336,360448,180224,360448⟩ 270336 10 9 25 35
  subdivision_8
  subdivision_9))))
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.exact_cover
