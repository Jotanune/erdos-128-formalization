import Inertia_PieceCover
namespace SparseHalfSuite.PieceCover
theorem subdivision_0 : Receipt ⟨180224,229376,0,90112,0,180224⟩ 21 0 :=
  (@Receipt.splitV ⟨180224,229376,0,90112,0,180224⟩ 90112 13 0 8 0
  (@Receipt.splitU ⟨180224,229376,0,90112,0,90112⟩ 45056 4 0 9 0
  (@Receipt.splitV ⟨180224,229376,0,45056,0,90112⟩ 45056 3 0 1 0
  (@Receipt.splitA ⟨180224,229376,0,45056,0,45056⟩ 204800 2 0 1 0
  (@Receipt.splitU ⟨180224,204800,0,45056,0,45056⟩ 22528 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,0,22528,0,45056⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,204800,22528,45056,0,45056⟩) (by decide) (by decide)))
  (Receipt.paid (b:=⟨204800,229376,0,45056,0,45056⟩) (by decide) (by decide)))
  (Receipt.paid (b:=⟨180224,229376,0,45056,45056,90112⟩) (by decide) (by decide)))
  (@Receipt.splitV ⟨180224,229376,45056,90112,0,90112⟩ 45056 2 0 7 0
  (@Receipt.splitA ⟨180224,229376,45056,90112,0,45056⟩ 204800 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,45056,90112,0,45056⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,45056,90112,0,45056⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨180224,229376,45056,90112,45056,90112⟩ 204800 5 0 2 0
  (@Receipt.splitU ⟨180224,204800,45056,90112,45056,90112⟩ 67584 2 0 3 0
  (@Receipt.splitV ⟨180224,204800,45056,67584,45056,90112⟩ 67584 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,45056,67584,45056,67584⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,204800,45056,67584,67584,90112⟩) (by decide) (by decide)))
  (@Receipt.splitV ⟨180224,204800,67584,90112,45056,90112⟩ 67584 1 0 2 0
  (Receipt.paid (b:=⟨180224,204800,67584,90112,45056,67584⟩) (by decide) (by decide))
  (@Receipt.splitA ⟨180224,204800,67584,90112,67584,90112⟩ 192512 1 0 1 0
  (Receipt.paid (b:=⟨180224,192512,67584,90112,67584,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨192512,204800,67584,90112,67584,90112⟩) (by decide) (by decide)))))
  (@Receipt.splitU ⟨204800,229376,45056,90112,45056,90112⟩ 67584 1 0 1 0
  (Receipt.paid (b:=⟨204800,229376,45056,67584,45056,90112⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,67584,90112,45056,90112⟩) (by decide) (by decide))))))
  (@Receipt.splitU ⟨180224,229376,0,90112,90112,180224⟩ 45056 2 0 6 0
  (@Receipt.splitV ⟨180224,229376,0,45056,90112,180224⟩ 135168 1 0 1 0
  (Receipt.paid (b:=⟨180224,229376,0,45056,90112,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,229376,0,45056,135168,180224⟩) (by decide) (by decide)))
  (@Receipt.splitV ⟨180224,229376,45056,90112,90112,180224⟩ 135168 4 0 2 0
  (@Receipt.splitA ⟨180224,229376,45056,90112,90112,135168⟩ 204800 3 0 1 0
  (@Receipt.splitU ⟨180224,204800,45056,90112,90112,135168⟩ 67584 1 0 2 0
  (Receipt.paid (b:=⟨180224,204800,45056,67584,90112,135168⟩) (by decide) (by decide))
  (@Receipt.splitV ⟨180224,204800,67584,90112,90112,135168⟩ 112640 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,67584,90112,90112,112640⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,204800,67584,90112,112640,135168⟩) (by decide) (by decide))))
  (Receipt.paid (b:=⟨204800,229376,45056,90112,90112,135168⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨180224,229376,45056,90112,135168,180224⟩ 204800 1 0 1 0
  (Receipt.paid (b:=⟨180224,204800,45056,90112,135168,180224⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨204800,229376,45056,90112,135168,180224⟩) (by decide) (by decide))))))
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.subdivision_0
