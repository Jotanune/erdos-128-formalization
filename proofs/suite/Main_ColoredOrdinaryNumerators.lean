import Main_ColoredMarkedNumerators
import Main_ColoredWedgeMoment
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts CubicLaw

def anchorBool (s p e:Bool) (a:ColourSix):Bool:=
  decide (a.1 0=s ∧ a.1 3=p ∧ a.2 0 3=e)

def swapUnits (a:ColourSix):Int:=
  let sh k:=swapColour (a.2 0 k) (a.2 3 k) (a.1 k)
  (if sh 1=sh 2 then flagBit (a.2 1 2) else 0)-(if a.1 1=a.1 2 then flagBit (a.2 1 2) else 0)

def rootedUnits (which:Fin 4) (s p e:Bool) (a:ColourSix):Int:=
  if anchorBool s p e a then
    match which.val with
    | 0=>2500*(20000*flagBit (a.2 0 1)-1956)
    | 1=>2500*(20000*(if a.1 1=(!s) then flagBit (a.2 0 1) else 0)-978)
    | 2=>(919-2500*flagBit (a.2 0 1))*(20000*flagBit (a.2 0 2)-1956)
    | _=>25000000*swapUnits a
  else 0

def rootKind : Fin 4→PlainPrice:=![.floor,.crossing,.window,.swap]

theorem rooted_exact (k:Fin 4) (s p e:Bool) (a:ColourSix):
    (rootedUnits k s p e a:ℝ)/50000000=(rootKind k).field s p e (489/20000) (919/2500) a:=by
  by_cases cond:a.1 0=s ∧ a.1 3=p ∧ a.2 0 3=e
  · have yes:anchorBool s p e a=true:=by simp [anchorBool,cond]
    fin_cases k <;>
      simp [rootedUnits,yes,rootKind,PlainPrice.field,rootFloor,rootCross,rootWindow,rootAnchor,
        swapRow,swapUnits,cond,flagBit_cast] <;> (try split_ifs) <;> ring
  · have no:anchorBool s p e a=false:=by simp [anchorBool,cond]
    fin_cases k <;> simp [rootedUnits,no,rootKind,PlainPrice.field,rootFloor,rootCross,rootWindow,rootAnchor,swapRow,cond]

def octMask (a:ColourSix) (i j:Fin 6) (s p:Bool):Int:=
  if a.1 i=s ∧ a.1 j=p then flagBit (a.2 i j) else 0

def cubicUnits (other:Bool) (a:ColourSix):Int:=
  let Y i:=flagBit (!a.1 i)
  let K i:=Y i-flagBit (a.1 i)
  25000000*octMask a 0 1 (!other) (!other)*(if other then Y 2-K 2 else Y 2)+
    (if other then 0 else 25000000)*octMask a 0 1 true false*K 2+
    2037500*K 0*K 1*K 2-1222500*Y 2

theorem cubic_exact (other:Bool) (a:ColourSix):
    (cubicUnits other a:ℝ)/50000000=cubicFeature other (489/20000) a:=by
  have mask i j s p:((octMask a i j s p:Int):ℝ)=cubicMask a s p (i,j):=by
    by_cases h:a.1 i=s ∧ a.1 j=p <;> simp [octMask,cubicMask,h,flagBit_cast]
  cases other <;> simp [cubicUnits,cubicFeature,cubicTest,pairSite,mask,flagBit_cast] <;> ring

def parityUnits (a:ColourSix):Int:=
  if cycleOnLarge a && a.1 5 then 50000000*(2-(flagBit (a.2 0 5)+flagBit (a.2 1 5)+flagBit (a.2 2 5)+
       flagBit (a.2 3 5)+flagBit (a.2 4 5))) else 0

theorem parity_exact (a:ColourSix):(parityUnits a:ℝ)/50000000=cycleParity a:=by
  unfold parityUnits cycleParity
  split <;> simp [outsideCount,flagBit_cast]

def wedgeUnits (inside:Bool) (a:ColourSix):Int:=
  if a.1 0=false ∧ a.1 1=(!inside) ∧ a.1 2=true ∧ a.2 0 1=true ∧ a.2 0 2=true then 50000000 else 0

theorem wedge_exact (inside:Bool) (a:ColourSix):(wedgeUnits inside a:ℝ)/50000000=wedgeFeature inside a:=by
  unfold wedgeUnits wedgeFeature
  split <;> norm_num

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.rooted_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.cubic_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.parity_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.wedge_exact
