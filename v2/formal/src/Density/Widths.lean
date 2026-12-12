import Density.CheckData

namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


def partialBand (b : Seal) (n i j : ℕ) : Bool :=
  b.band.valid && decide (b.head.tiles.size=n) && b.covers false i j

theorem band_part {b : Seal} {n i j : ℕ} (h : partialBand b n i j=true) :
    (b.band.valid=true ∧ b.head.tiles.size=n) ∧ b.Cover false i j := by
  simp only [partialBand,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,Seal.cover h.2⟩

theorem band_accept {b : Seal} {n : ℕ} (h : b.band.valid=true ∧ b.head.tiles.size=n)
    (g : b.Cover false 0 n) : b.Good false := by
  refine ⟨h.1,?_⟩
  rw [h.2]
  exact g

end L128.Density.Data
#print axioms L128.Density.Data.band_accept
