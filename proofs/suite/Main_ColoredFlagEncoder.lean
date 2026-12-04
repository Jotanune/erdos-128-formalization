import Main_ColoredPermutationEnumeration
import Main_ColoredOrbitHistogram
import Main_ColoredSquareFlags
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger Cuts

def orderedPairs (n:Nat):List (Fin n×Fin n):=(List.finRange n).flatMap (fun i=>
  ((List.finRange n).filter (i<·)).map (fun j=>(i,j)))

def binary (bits:List Bool):Nat:=bits.foldr Nat.bit 0

def flagCode {n:Nat} (a:ColourData n):Nat:=
  binary (((List.finRange n).map (fun i=>!(a.1 i)))++(orderedPairs n).map (fun (i,j)=>a.2 i j))

def cutDown {n m:Nat} (a:ColourData n) (v:Fin m→Fin n):Nat:=flagCode (inducedColours a v)

structure Shape where
  roots:Array Int
  flags:Array Int
  widths:Array Nat
  offsets:Array Nat
  factor:Int
deriving Inhabited

def readShape (r f w o:String) (d:Int):Option Shape:=do
  let roots←parseInts r
  let flags←parseInts f
  return ⟨roots,flags,readArray w,readArray o,d⟩

def rowStart (n i:Nat):Nat:=i*(2*n-i+1)/2
def packed (n i j:Nat):Nat:=rowStart n i+(j-i)
def key (a:Array Int) (code:Nat):Option Nat:=
  let i:=a[code]?.getD (-1)
  if i<0 then none else some i.toNat

def Shape.position (s:Shape) (root left right:Nat) (reverse:Bool):Option Nat:=do
  let t←key s.roots root
  let l←key s.flags left
  let r←key s.flags right
  let n←s.widths[t]?
  let start←s.offsets[t]?
  guard (l<n ∧ r<n)
  let a:=if reverse then r else l
  let b:=if reverse then l else r
  guard (a≤b)
  return start+packed n a b

def Shape.bucket (s:Shape) (k m:Nat) (a:ColourData (k+(m+m))) (reverse:Bool):Option Nat:=
  let root:=Fin.castAdd (m+m)
  let left:Fin (k+m)→Fin (k+(m+m)):=Fin.append root (fun j=>Fin.natAdd k (Fin.castAdd m j))
  let right:Fin (k+m)→Fin (k+(m+m)):=Fin.append root (fun j=>Fin.natAdd k (Fin.natAdd m j))
  s.position (cutDown a root) (cutDown a left) (cutDown a right) reverse

def Shape.ownerOf (s:Shape) (k m:Nat) (a:ColourData (k+m)):Option (Nat×Nat):=do
  let root←key s.roots (cutDown a (Fin.castAdd m))
  let flag←key s.flags (flagCode a)
  let n←s.widths[root]?
  guard (flag<n)
  return (root,flag)

/-- A flag score on a single extension may depend arbitrarily on its finite
root code. The same function is applied on both independent extensions. -/
theorem arbitrary_flag_square {I J:Type} [Fintype I] [DecidableEq I] [Fintype J]
    (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:R3Spectral.V I) (hw:capacities w)
    (k m:Nat) (s:Shape) (g:Option (Nat×Nat)→J→ℝ):
    0≤average (sample w (k+(m+m))) (fun u=>
      squareFlag k m (fun a=>g (s.ownerOf k m a)) (observation E S u)):=by
  apply observed_flag_square E S w hw

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.arbitrary_flag_square
