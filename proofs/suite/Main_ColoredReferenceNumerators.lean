import Main_ColoredOrdinaryNumerators
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum PentagonGluing

def pairUnits (a:ColourSix) (S R:Finset (Fin 6)) (p:Fin 6×Fin 6):Int:=
  if p.1∈S ∧ p.2∈R then flagBit (a.2 p.1 p.2) else 0
def memberUnits (S:Finset (Fin 6)) (i:Fin 6):Int:=if i∈S then 1 else 0

def residualUnits (a:ColourSix) (S R:Finset (Fin 6)) (center other:Bool) (z:(Fin 6×Fin 6)×(Fin 6×Fin 6)):Int:=
  let A:=if other then Sᶜ else S
  let K i:=memberUnits Sᶜ i-memberUnits S i
  let r:=memberUnits R
  let first:=25000000*pairUnits a A A z.1-1222500
  let size:=if center then r z.2.1 else r z.2.1*r z.2.2
  let left:=if center then K z.1.1 else K z.1.1*r z.1.2
  let rr:=pairUnits a R R z.2
  let right:=if other then -(12500000*(pairUnits a Sᶜ Sᶜ z.2+rr)) else 25000000*pairUnits a S R z.2
  let curve:=if center then 2037500*K z.2.1 else 6250000*rr
  first*size+left*right+K z.1.1*K z.1.2*curve

def referenceUnits (two edge center other:Bool) (a:ColourSix):Int:=
  let E i j:=a.2 i j=true
  let S:=univ.filter (fun i=>a.1 i=true)
  let v:=refPermutation two
  let p:=(v 0,v 1)
  if p.1∈S ∧ (two=true→p.2∈S ∧ decide (E p.1 p.2)=edge) then
    residualUnits a S (Sᶜ\commonMark E S two p) center other ((v 2,v 3),(v 4,v 5))
  else 0

theorem member_exact (S:Finset (Fin 6)) (i:Fin 6):(memberUnits S i:ℝ)=memberPay S i:=by
  by_cases h:i∈S <;> simp [memberUnits,memberPay,h]

theorem pair_exact (a:ColourSix) (S R:Finset (Fin 6)) (p:Fin 6×Fin 6):
    (pairUnits a S R p:ℝ)=pairSame (matrixOf (fun i j=>a.2 i j=true)) S R p:=by
  by_cases h:p.1∈S ∧ p.2∈R <;> cases e:a.2 p.1 p.2 <;> simp [pairUnits,pairSame,matrixOf,flagBit,h,e]

theorem residual_exact (a:ColourSix) (S R:Finset (Fin 6)) (c o:Bool) (z:(Fin 6×Fin 6)×(Fin 6×Fin 6)):
    (residualUnits a S R c o z:ℝ)/50000000=residualKernel (matrixOf (fun i j=>a.2 i j=true)) S R c o (489/20000) z:=by
  cases c <;> cases o <;>
    simp [residualUnits,residualKernel,anchorPolynomial,leading,independentProduct,member_exact,pair_exact] <;> ring

theorem reference_exact (two e c o:Bool) (a:ColourSix):
    (referenceUnits two e c o a:ℝ)/50000000=referenceFeature two e c o (489/20000) a:=by
  unfold referenceUnits referenceFeature referenceDraw referenceAnchor
  simp only [Function.comp_apply,id_eq]
  split <;> simp_all [residual_exact]
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.member_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.pair_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.residual_exact
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.reference_exact
