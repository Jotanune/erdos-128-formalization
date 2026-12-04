import Main_ForestArchiveBitmap
import Main_ForestArchiveCohort
namespace SparseHalfSuite.Cuts.Archive
open Forest
def indexedBits (n : ℕ) (book : ℕ→Option CertifiedBox)
    (pass : upperMeasured Historical.tape book n=true) (a : Array Bool)
    (selected : agreesOn a (fun e=>(book e).isSome)=true) : UpperCover Historical.tape :=
  UpperCover.fromBits (UpperCover.ofIndexed (n:=n) book pass) a selected

theorem indexedBits_active {n : ℕ} (book : ℕ→Option CertifiedBox)
    (pass : upperMeasured Historical.tape book n=true) (a : Array Bool)
    (selected : agreesOn a (fun e=>(book e).isSome)=true) (e : ℕ) :
    (indexedBits n book pass a selected).active e=lit a e := rfl
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.indexedBits_active
