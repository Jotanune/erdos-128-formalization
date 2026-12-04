import Main_ColoredReferenceNumerators
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing

def pairBool (a:ColourSix) (s r:Fin 6→Bool) (p:Fin 6×Fin 6):Int:=
  if s p.1 && r p.2 then flagBit (a.2 p.1 p.2) else 0
def residualBool (a:ColourSix) (s r:Fin 6→Bool) (center other:Bool) (z:(Fin 6×Fin 6)×(Fin 6×Fin 6)):Int:=
  let b:=fun i=>!(s i)
  let A:=if other then b else s
  let K i:=flagBit (b i)-flagBit (s i)
  let first:=25000000*pairBool a A A z.1-1222500
  let size:=if center then flagBit (r z.2.1) else flagBit (r z.2.1)*flagBit (r z.2.2)
  let left:=if center then K z.1.1 else K z.1.1*flagBit (r z.1.2)
  let rr:=pairBool a r r z.2
  let right:=if other then -(12500000*(pairBool a b b z.2+rr)) else 25000000*pairBool a s r z.2
  let curve:=if center then 2037500*K z.2.1 else 6250000*rr
  first*size+left*right+K z.1.1*K z.1.2*curve

def markSet (P:Fin 6→Bool):Finset (Fin 6):=univ.filter (fun i=>P i=true)
theorem mem_markSet (P:Fin 6→Bool) (i:Fin 6):i∈markSet P ↔ P i=true:=by simp [markSet]
theorem complement_markSet (P:Fin 6→Bool):(markSet P)ᶜ=markSet (fun i=>!(P i)):=by
  ext i;cases h:P i <;> simp [mem_markSet,h]
theorem bool_member (P:Fin 6→Bool) (i:Fin 6):memberUnits (markSet P) i=flagBit (P i):=by
  cases h:P i <;> simp [memberUnits,mem_markSet,h,flagBit]
theorem bool_pair (a:ColourSix) (P Q:Fin 6→Bool) (p:Fin 6×Fin 6):
    pairUnits a (markSet P) (markSet Q) p=pairBool a P Q p:=by
  simp only [pairUnits,mem_markSet,pairBool,Bool.and_eq_true]
theorem residual_fast_eq (a:ColourSix) (s r:Fin 6→Bool) (c o:Bool) (z:(Fin 6×Fin 6)×(Fin 6×Fin 6)):
    residualUnits a (markSet s) (markSet r) c o z=residualBool a s r c o z:=by
  cases o <;> simp only [residualUnits,residualBool,complement_markSet,Bool.false_eq_true,if_false,if_true,bool_pair,bool_member]
def referenceBool (two e c o:Bool) (a:ColourSix):Int:=
  let v:=refPermutation two
  let p:=(v 0,v 1)
  let rem i:=!a.1 i && !(a.2 p.1 i && (!two || a.2 p.2 i))
  if a.1 p.1 && (!two || (a.1 p.2 && decide (a.2 p.1 p.2=e))) then
    residualBool a a.1 rem c o ((v 2,v 3),(v 4,v 5))
  else 0

theorem residual_shore (a:ColourSix) (two:Bool) (p:Fin 6×Fin 6):
    (markSet a.1)ᶜ\commonMark (fun i j=>a.2 i j=true) (markSet a.1) two p=
    markSet (fun i=>!a.1 i && !(a.2 p.1 i && (!two || a.2 p.2 i))):=by
  ext i
  cases two <;> cases x:a.1 i <;> cases y:a.2 p.1 i <;> cases z:a.2 p.2 i <;>
    simp [commonMark,mem_markSet,x,y,z]

theorem reference_fast_eq (two e c o:Bool) (a:ColourSix):
    referenceBool two e c o a=referenceUnits two e c o a:=by
  let v:=refPermutation two
  let p:=(v 0,v 1)
  have cond:(a.1 p.1 && (!two || (a.1 p.2 && decide (a.2 p.1 p.2=e))))=true ↔
      p.1∈markSet a.1 ∧ (two=true→p.2∈markSet a.1 ∧ decide (a.2 p.1 p.2=true)=e):=by
    cases two <;> cases a₁:a.1 p.1 <;> cases a₂:a.1 p.2 <;> cases a₃:a.2 p.1 p.2 <;> cases e <;> simp [mem_markSet,a₁,a₂,a₃]
  unfold referenceBool referenceUnits
  change (if (a.1 p.1 && (!two || (a.1 p.2 && decide (a.2 p.1 p.2=e))))=true then _ else 0)=
    (if p.1∈markSet a.1 ∧ (two=true→p.2∈markSet a.1 ∧ decide (a.2 p.1 p.2=true)=e) then _ else 0)
  by_cases hit:p.1∈markSet a.1 ∧ (two=true→p.2∈markSet a.1 ∧ decide (a.2 p.1 p.2=true)=e)
  · rw [if_pos (cond.mpr hit),if_pos hit]
    change _=residualUnits a (markSet a.1) ((markSet a.1)ᶜ\commonMark _ (markSet a.1) two p) c o _
    rw [residual_shore,residual_fast_eq]
  · rw [if_neg (fun h=>hit (cond.mp h)),if_neg hit]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mem_markSet
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.complement_markSet
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bool_member
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.bool_pair
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.residual_fast_eq
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.residual_shore
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.reference_fast_eq
