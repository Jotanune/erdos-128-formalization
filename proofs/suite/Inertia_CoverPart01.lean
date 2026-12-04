import Inertia_PieceCover
namespace SparseHalfSuite.PieceCover
theorem subdivision_1 : Receipt ⟨180224,229376,90112,180224,0,90112⟩ 12 0 :=
  (@Receipt.splitU ⟨180224,229376,90112,180224,0,90112⟩ 135168 6 0 6 0
  (@Receipt.splitV ⟨180224,229376,90112,135168,0,90112⟩ 45056 2 0 4 0
  (@Receipt.splitA ⟨180224,229376,90112,135168,0,45056⟩ 204800 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,90112,135168,0,45056⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,90112,135168,0,45056⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨180224,229376,90112,135168,45056,90112⟩ 204800 2 0 2 0
  (@Receipt.splitU ⟨180224,204800,90112,135168,45056,90112⟩ 112640 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,90112,112640,45056,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,204800,112640,135168,45056,90112⟩) (by decide) (by decide)))
  (@Receipt.splitU ⟨204800,229376,90112,135168,45056,90112⟩ 112640 1 0 1 0
  (Receipt.paid (b:=⟨204800,229376,90112,112640,45056,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,112640,135168,45056,90112⟩) (by decide) (by decide)))))
  (@Receipt.splitV ⟨180224,229376,135168,180224,0,90112⟩ 45056 2 0 4 0
  (@Receipt.splitA ⟨180224,229376,135168,180224,0,45056⟩ 204800 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,135168,180224,0,45056⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,135168,180224,0,45056⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨180224,229376,135168,180224,45056,90112⟩ 204800 2 0 2 0
  (@Receipt.splitU ⟨180224,204800,135168,180224,45056,90112⟩ 157696 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,135168,157696,45056,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,204800,157696,180224,45056,90112⟩) (by decide) (by decide)))
  (@Receipt.splitU ⟨204800,229376,135168,180224,45056,90112⟩ 157696 1 0 1 0
  (Receipt.paid (b:=⟨204800,229376,135168,157696,45056,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,157696,180224,45056,90112⟩) (by decide) (by decide))))))
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.subdivision_1
