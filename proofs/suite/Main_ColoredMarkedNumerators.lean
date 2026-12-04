import Main_ColoredBooleanQuota
import Main_ColoredArchiveFeatures
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts

def mx (a:MarkedSix) (i:Fin 6):Int:=flagBit (a.1.1 i)
def my (a:MarkedSix) (i:Fin 6):Int:=1-mx a i
def mu (a:MarkedSix) (i:Fin 6):Int:=flagBit (a.2 i)
def mb (a:MarkedSix) (chosen:Bool) (i:Fin 6):Int:=if chosen then mu a i else my a i-mu a i
def md (a:MarkedSix) (m:Bool) (s t:Fin 6):Int:=my a s*mb a m t

def purchaseUnits (a:MarkedSix) (m c:Bool) (h:Int) (v s t:Fin 6):Int:=
  let z:=4*mx a v*md a m s t+h*my a v*((my a s-mx a s)*mb a m t)+(2-h)*mb a m v*((my a s-mx a s)*my a t)
  if c then 4*md a m s t-z else z

def saturatedUnits (a:MarkedSix) (c:Bool) (i j:Fin 6):Int:=
  let z:=2*(mx a i+mu a i)*mb a false j+mb a false i*(my a j-mx a j-2*mu a j)
  if c then 2*mb a false j-z else z

def markedUnits (k:MarkPrice) (a:MarkedSix):Int:=
  match k with
  | .threshold m p e=>
    if a.1.1 0=false ∧ a.2 0=m ∧ a.1.1 2=p ∧ a.1.2 0 2=e ∧ a.1.1 1=true then
      (if m then 1 else -1)*(20000*flagBit (a.1.2 0 1)-10000) else 0
  | .buy m c r=>
    625*flagBit (a.1.2 0 1)*purchaseUnits a m c r.val 0 2 3*purchaseUnits a m c r.val 1 4 5-
      489*md a m 2 3*md a m 4 5
  | .saturated c=>
    2500*flagBit (a.1.2 0 1)*saturatedUnits a c 0 2*saturatedUnits a c 1 3-489*mb a false 2*mb a false 3
  | .regime _=>20000*mu a 0-10000*(my a 1-mx a 1)

theorem flagBit_cast (b:Bool):((flagBit b:Int):ℝ)=bit b:=by cases b <;> norm_num [flagBit,bit]

theorem mark_cast (a:MarkedSix) (m:Bool) (i:Fin 6):
    (mx a i:ℝ)=markedX a i ∧ (my a i:ℝ)=markedY a i ∧
    (mu a i:ℝ)=markedU a i ∧ (mb a m i:ℝ)=cohort a m i:=by
  cases m <;> simp [mx,my,mu,mb,markedX,markedY,markedU,cohort,flagBit_cast]

theorem purchase_cast (a:MarkedSix) (m c:Bool) (h:Int) (v s t:Fin 6):
    (purchaseUnits a m c h v s t:ℝ)=
      (let Y:=markedY a
       let B:=cohort a m
       let f:=markedPay (markedX a) Y B h
       if c then opposingPay Y B f v (s,t) else f v (s,t)):=by
  have x i:((mx a i:Int):ℝ)=markedX a i:=(mark_cast a m i).1
  have y i:((my a i:Int):ℝ)=markedY a i:=(mark_cast a m i).2.1
  have b i:((mb a m i:Int):ℝ)=cohort a m i:=(mark_cast a m i).2.2.2
  cases c <;> simp [purchaseUnits,md,markedPay,opposingPay,markedDen,x,y,b]

theorem saturated_cast (a:MarkedSix) (c:Bool) (i j:Fin 6):
    (saturatedUnits a c i j:ℝ)=
      (let R:=cohort a false
       let f:=exhaustedPay (markedX a) (markedU a) R (markedY a-markedX a)
       if c then 2*R j-f i j else f i j):=by
  have x i:((mx a i:Int):ℝ)=markedX a i:=(mark_cast a false i).1
  have y i:((my a i:Int):ℝ)=markedY a i:=(mark_cast a false i).2.1
  have u i:((mu a i:Int):ℝ)=markedU a i:=(mark_cast a false i).2.2.1
  have b i:((mb a false i:Int):ℝ)=cohort a false i:=(mark_cast a false i).2.2.2
  cases c <;> simp [saturatedUnits,exhaustedPay,x,y,u,b]

theorem marked_units_exact (k:MarkPrice) (a:MarkedSix):
    (markedUnits k a:ℝ)/20000=k.field (489/20000) a:=by
  cases k with
  | threshold m p e=>
    by_cases h:a.1.1 0=false ∧ a.2 0=m ∧ a.1.1 2=p ∧ a.1.2 0 2=e <;>
      cases m <;> cases ht:a.1.1 1 <;>
      simp [markedUnits,MarkPrice.field,thresholdRow,markedAnchor,signedPrice,h,ht,flagBit_cast] <;> ring
  | buy m c r=>
    have y i:((my a i:Int):ℝ)=markedY a i:=(mark_cast a m i).2.1
    have b i:((mb a m i:Int):ℝ)=cohort a m i:=(mark_cast a m i).2.2.2
    cases c <;>
      simp [markedUnits,MarkPrice.field,buyFeature,markedPurchaseRow,markMatrix,markedDen,md,flagBit_cast,purchase_cast,y,b] <;> ring
  | saturated c=>
    have b i:((mb a false i:Int):ℝ)=cohort a false i:=(mark_cast a false i).2.2.2
    cases c <;> simp [markedUnits,MarkPrice.field,saturationFeature,exhaustedRow,markMatrix,flagBit_cast,saturated_cast,b] <;> ring
  | regime r=>
    have x i:((mx a i:Int):ℝ)=markedX a i:=(mark_cast a r i).1
    have y i:((my a i:Int):ℝ)=markedY a i:=(mark_cast a r i).2.1
    have u i:((mu a i:Int):ℝ)=markedU a i:=(mark_cast a r i).2.2.1
    simp [markedUnits,MarkPrice.field,markRegime,x,y,u];ring

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.flagBit_cast
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.mark_cast
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.purchase_cast
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.saturated_cast
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.marked_units_exact
