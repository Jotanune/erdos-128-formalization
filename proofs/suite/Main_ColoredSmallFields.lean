import Main_ColoredSmallerMasks
import Main_ColoredMarkedNumerators
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger

def classUnit {n:Nat} (a:AuxMask n) (s:Fin 3) (i:Fin n):Int:=
  if s=0 then flagBit (a.1.1 i) else if s=1 then flagBit (a.2 i) else 1-flagBit (a.1.1 i)-flagBit (a.2 i)
def edgeUnit {n:Nat} (a:AuxMask n) (i j:Fin n):Int:=flagBit (a.1.2 i j)
def eqUnit {α:Type} [DecidableEq α] (u v:α):Int:=if u=v then 1 else 0

inductive CoreField where
  | threshold (marked:Bool) (partner:Fin 3) (ed:Bool)
  | pair

def CoreField.num (f:CoreField) (a:AuxMask 5):Int:=
  let E:=edgeUnit a
  let X:=classUnit a 0
  let M:=classUnit a 1
  match f with
  | .threshold marked partner edge=>
    let g:=classUnit a (if marked then 1 else 2) 0*classUnit a partner 2*eqUnit (a.1.2 0 2) edge*X 1
    (if marked then 1 else -1)*g*(23500000*E 0 1-9400000)
  | .pair=>
    (X 2*M 0*M 1*E 0 1)*(2350000-11750000*(1-E 0 2)*(1-E 1 2))

inductive SubcutField where
  | smaller
  | cut (low:Bool) (s t:Fin 3) (edge:Bool)
  | cubic (other:Bool)
  | global (other:Bool)
  | flip (other:Bool) (side:Fin 3) (edge:Bool)
  | quota (rate:Fin 3) (other:Bool) (tail:Option (Fin 3))

def SubcutField.num (f:SubcutField) (a:AuxMask 4):Int:=
  let X:=classUnit a 0
  let Y i:=1-X i
  let M:=classUnit a 1
  let R:=classUnit a 2
  let e:=edgeUnit a 0 1
  match f with
  | .smaller=>23500000*(R 0-M 0)
  | .cut low s t edge=>
    classUnit a s 2*classUnit a t 3*eqUnit (a.1.2 2 3) edge*
      ((if low then 940000 else 1000000)*Y 0*Y 1-11750000*e*(M 0*M 1+R 0*R 1))
  | .cubic other=>
    let K i:=1-2*M i
    let Z i:=1-M i
    (if other then 11750000*Z 0*Z 1*e*(Z 2-K 2) else 11750000*M 0*M 1*e*Z 2+
      11750000*K 2*M 0*Z 1*e)-574575*Z 2+957625*K 0*K 1*K 2
  | .global other=>
    let U:=if other then R else M
    11750000*e*(eqUnit (X 0+U 0) (X 1+U 1)-eqUnit (X 0) (X 1))
  | .flip other s edge=>
    let U:=if other then R else M
    let V:=if other then M else R
    23500000*U 0*classUnit a s 2*eqUnit (a.1.2 0 2) edge*e*(V 1-U 1)
  | .quota rate other tail=>
    let s:Int:=rate.val
    let within (G:Fin 4→Int):=e*G 0*G 1
    let across (F G:Fin 4→Int):=e*(F 0*G 1+F 1*G 0)
    let t i:=5-10*X i-s*M i
    let base:=if other then (10-s)^2*within M+10*(10-s)*across M R+100*within R
              else 100*within X+10*s*across X M+s^2*within M
    let price:=if other then -(10-s)*across M R-20*within R else 10*across X R+s*across M R
    let bill:=base*R 2+t 2*price
    match tail with
    | some j=>117500*bill*classUnit a j 3-574575*R 2*classUnit a j 3+
      7661*t 0*t 1*t 2*classUnit a j 3
    | none=>117500*(bill*R 3+t 2*t 3*within R)-574575*R 2*R 3

theorem core_threshold_form (a:AuxMask 5) (m:Bool) (s:Fin 3) (e:Bool):
    ((CoreField.threshold m s e).num a:ℝ)/23500000=
    (if m then (1:ℝ) else -1)*(classUnit a (if m then 1 else 2) 0:ℝ)*
    (classUnit a s 2:ℝ)*(eqUnit (a.1.2 0 2) e:ℝ)*(classUnit a 0 1:ℝ)*((edgeUnit a 0 1:ℝ)-2/5):=by
  cases m <;> simp [CoreField.num] <;> ring

theorem secondary_cut_form (a:AuxMask 4) (low:Bool) (s t:Fin 3) (e:Bool):
    ((SubcutField.cut low s t e).num a:ℝ)/23500000=
    (classUnit a s 2:ℝ)*(classUnit a t 3:ℝ)*(eqUnit (a.1.2 2 3) e:ℝ)*
      ((if low then (1/25:ℝ) else 2/47)*(1-(classUnit a 0 0:ℝ))*(1-(classUnit a 0 1:ℝ))-
      (edgeUnit a 0 1:ℝ)*((classUnit a 1 0:ℝ)*(classUnit a 1 1:ℝ)+(classUnit a 2 0:ℝ)*(classUnit a 2 1:ℝ))/2):=by
  cases low <;> simp [SubcutField.num] <;> ring
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.core_threshold_form
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.secondary_cut_form
