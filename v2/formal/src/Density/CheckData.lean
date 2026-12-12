import Density.Data

namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue_valid)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


def validPack (six : Bool) (x : Seal) : Bool :=
  x.band.valid && x.covers six 0 x.head.tiles.size

theorem pack_ok {six : Bool} {x : Seal} (h : validPack six x=true) : x.Good six := by
  simp only [validPack,Bool.and_eq_true] at h
  exact ⟨h.1,Seal.cover h.2⟩

theorem block_ok {ls : List Seal} {six : Bool} {n : ℕ}
    (h : ls.all (validPack six)=true) : (shelves n ls).Good six :=
  shelves_good (fun x hx=>pack_ok (List.all_eq_true.mp h x hx)) n

theorem gram_ok {ls : List MatrixBlock} {n : ℕ}
    (h : ls.all MatrixBlock.valid=true) : (L128.Balance.Gram.catalogue n ls).Valid :=
  catalogue_valid (List.all_eq_true.mp h)

end L128.Density.Data
#print axioms L128.Density.Data.block_ok
#print axioms L128.Density.Data.gram_ok
