import Main_ColoredHistogramLaw
import Main_ColoredSparseOrbit
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

def compressFrom (key copies:Nat):List Nat→List (Nat×Nat)
  | []=>[(key,copies)]
  | a::t=>if a=key then compressFrom key (copies+1) t else (key,copies)::compressFrom a 1 t

def compressWords (xs:List Nat):List (Nat×Nat):=
  match xs.mergeSort (·≤·) with
  | []=>[]
  | h::t=>compressFrom h 1 t

theorem compressFrom_price (xs:List Nat) (key copies:Nat) (f:Nat→Int):
    ((compressFrom key copies xs).map (fun p=>(p.2:Int)*f p.1)).sum=(copies:Int)*f key+(xs.map f).sum:=by
  induction xs generalizing key copies with
  | nil=>simp [compressFrom]
  | cons h t ih=>
    by_cases eq:h=key <;> simp [compressFrom,eq,ih,add_mul,add_assoc]

theorem compressed_prices (xs:List Nat) (f:Nat→Int):
    ((compressWords xs).map (fun p=>(p.2:Int)*f p.1)).sum=(xs.map f).sum:=by
  have perm:=((List.mergeSort_perm xs (·≤·)).map f).sum_eq
  cases h:xs.mergeSort (·≤·) with
  | nil=>simpa only [compressWords,h,List.map_nil,List.sum_nil] using perm
  | cons a t=>simpa only [compressWords,h,compressFrom_price,Nat.cast_one,one_mul,List.map_cons,List.sum_cons] using perm

def weightedWords (rows:List (Nat×Nat)) (rowsAt:Nat→Column):Column:=
  rows.flatMap (fun p=>(rowsAt p.1).map (fun e=>(e.1,(p.2:Int)*e.2)))

theorem repeated_coordinate (c:Column) (t:Int) (j:Nat):
    incidence j (c.map (fun p=>(p.1,t*p.2)))=t*incidence j c:=by
  simpa only using scale_numerator c (fun _=>t) j

theorem weighted_coordinate (xs:List Nat) (f:Nat→Column) (j:Nat):
    incidence j (weightedWords (compressWords xs) f)=incidence j (xs.flatMap f):=by
  simp only [weightedWords,incidence_flatMap,repeated_coordinate]
  exact compressed_prices xs (fun x=>incidence j (f x))

theorem histogram_ext (n:Nat) (a b:Column) (same:∀ j,j<n→incidence j a=incidence j b):
    histogram n a=histogram n b:=by
  have len (c:Column):(histogram n c).size=n:=by simp [histogram,addColumn_size]
  apply Array.ext (by rw [len,len])
  intro i ha hb
  have hi:i<n:=by simpa only [len] using ha
  have e:atW (histogram n a) i=atW (histogram n b) i:=by rw [histogram_at _ _ hi,histogram_at _ _ hi,same i hi]
  simpa only [atW,getElem?_pos (histogram n a) i ha,getElem?_pos (histogram n b) i hb,Option.getD_some] using e

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.compressFrom_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.compressed_prices
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.repeated_coordinate
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.weighted_coordinate
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.histogram_ext
