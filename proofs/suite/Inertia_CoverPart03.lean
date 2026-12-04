import Inertia_PieceCover
namespace SparseHalfSuite.PieceCover
theorem subdivision_3 : Receipt ⟨180224,229376,135168,180224,90112,135168⟩ 17 0 :=
  (@Receipt.splitA ⟨180224,229376,135168,180224,90112,135168⟩ 204800 9 0 8 0
  (@Receipt.splitU ⟨180224,204800,135168,180224,90112,135168⟩ 157696 6 0 3 0
  (@Receipt.splitV ⟨180224,204800,135168,157696,90112,135168⟩ 112640 2 0 4 0
  (@Receipt.splitA ⟨180224,204800,135168,157696,90112,112640⟩ 192512 1 0 1 0
  (Receipt.paid (b:=⟨180224,192512,135168,157696,90112,112640⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨192512,204800,135168,157696,90112,112640⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨180224,204800,135168,157696,112640,135168⟩ 192512 2 0 2 0
  (@Receipt.splitU ⟨180224,192512,135168,157696,112640,135168⟩ 146432 1 0 1 0
  (Receipt.paid (b:=⟨180224,192512,135168,146432,112640,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨180224,192512,146432,157696,112640,135168⟩) (by decide) (by decide)))
  (@Receipt.splitU ⟨192512,204800,135168,157696,112640,135168⟩ 146432 1 0 1 0
  (Receipt.paid (b:=⟨192512,204800,135168,146432,112640,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨192512,204800,146432,157696,112640,135168⟩) (by decide) (by decide)))))
  (@Receipt.splitV ⟨180224,204800,157696,180224,90112,135168⟩ 112640 1 0 2 0
  (Receipt.paid (b:=⟨180224,204800,157696,180224,90112,112640⟩) (by decide) (by decide))
  (@Receipt.splitA ⟨180224,204800,157696,180224,112640,135168⟩ 192512 1 0 1 0
  (Receipt.paid (b:=⟨180224,192512,157696,180224,112640,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨192512,204800,157696,180224,112640,135168⟩) (by decide) (by decide)))))
  (@Receipt.splitU ⟨204800,229376,135168,180224,90112,135168⟩ 157696 4 0 4 0
  (@Receipt.splitV ⟨204800,229376,135168,157696,90112,135168⟩ 112640 2 0 2 0
  (@Receipt.splitA ⟨204800,229376,135168,157696,90112,112640⟩ 217088 1 0 1 0
  (Receipt.paid (b:=⟨204800,217088,135168,157696,90112,112640⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨217088,229376,135168,157696,90112,112640⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨204800,229376,135168,157696,112640,135168⟩ 217088 1 0 1 0
  (Receipt.paid (b:=⟨204800,217088,135168,157696,112640,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨217088,229376,135168,157696,112640,135168⟩) (by decide) (by decide))))
  (@Receipt.splitV ⟨204800,229376,157696,180224,90112,135168⟩ 112640 2 0 2 0
  (@Receipt.splitA ⟨204800,229376,157696,180224,90112,112640⟩ 217088 1 0 1 0
  (Receipt.paid (b:=⟨204800,217088,157696,180224,90112,112640⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨217088,229376,157696,180224,90112,112640⟩) (by decide) (by decide)))
  (@Receipt.splitA ⟨204800,229376,157696,180224,112640,135168⟩ 217088 1 0 1 0
  (Receipt.paid (b:=⟨204800,217088,157696,180224,112640,135168⟩) (by decide) (by decide))
  (Receipt.paid (b:=⟨217088,229376,157696,180224,112640,135168⟩) (by decide) (by decide))))))
end SparseHalfSuite.PieceCover
#print axioms SparseHalfSuite.PieceCover.subdivision_3
