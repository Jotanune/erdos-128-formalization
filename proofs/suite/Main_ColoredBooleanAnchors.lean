import Main_ColoredAnchoredMenuRows
import Main_ColoredScalarRecord
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
def anchorWeights (a b : ℚ):Fin 6→ℚ:=![1-3*a-3*b+2*a^2+2*b^2+a*b,2*a^2-a-a*b,
    2*b^2-b-a*b,a*b,4*a-4*a^2,4*b-4*b^2]
def anchorQuotas (lo hi : ℚ):Fin 4→ℚ×ℚ:=
  ![(0,(1/2)/(1-hi)),(1,(1/2-lo)/(1-lo)),(0,1),(1,1/2)]
def basisUnits : Fin 6→ℤ×ℤ:=![(0,0),(2,0),(0,2),(2,2),(1,0),(0,1)]
def occupancyUnits (j : Fin 6) (neighbour small : Bool):ℤ:=
  if neighbour then 2 else if small then (basisUnits j).1 else (basisUnits j).2
def anchorNumerator (j : Fin 6) (n b m c e : Bool):ℤ:=
  occupancyUnits j n b*occupancyUnits j m c*((if e then 10000 else 0)-1956)

theorem anchor_price_units (j : Fin 6) (n b m c e : Bool):
    ((anchorNumerator j n b m c e:ℤ):ℝ)/80000 =
      ((if e then (1:ℝ) else 0)/2-4*(489/20000))*
      anchorOccupancy n b (anchorBasis j).1 (anchorBasis j).2*
      anchorOccupancy m c (anchorBasis j).1 (anchorBasis j).2 :=by
  have units (p q : Bool) : ((occupancyUnits j p q:ℤ):ℝ)=
      2*anchorOccupancy p q (anchorBasis j).1 (anchorBasis j).2:=by
    fin_cases j <;> cases p <;> cases q <;> norm_num [occupancyUnits,basisUnits,anchorOccupancy,anchorBasis]
  unfold anchorNumerator
  push_cast
  rw [units,units]
  cases e <;> norm_num <;> ring

theorem anchor_menu_cast (lo hi : ℚ) (k : Fin 4) (j : Fin 6) :
    let q:=anchorQuotas lo hi k
    ((anchorWeights q.1 q.2 j:ℚ):ℝ)=anchorCoeff (rootMenu lo hi k).1 (rootMenu lo hi k).2 j:=by
  have weights (a b : ℚ):((anchorWeights a b j:ℚ):ℝ)=anchorCoeff a b j:=by
    fin_cases j <;> simp [anchorWeights,anchorCoeff]
  dsimp only
  rw [weights]
  fin_cases k <;> simp [rootMenu,anchorQuotas]

structure AnchorPrice where
  lo : ℚ
  hi : ℚ
  choice : Fin 4
  prices : Fin 6→ℚ

def AnchorPrice.check (r : AnchorPrice):Bool:=
  let q:=anchorQuotas r.lo r.hi r.choice
  decide (0≤r.lo ∧ r.hi≤1/2 ∧ ∀ j,r.prices j=anchorWeights q.1 q.2 j)

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
theorem AnchorPrice.physical (r : AnchorPrice) (ok : r.check=true)
    (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (bad : (489/20000:ℝ)≤beta (matrixOf E) w) (lo : (r.lo:ℝ)≤value w S) (hi : value w S≤(r.hi:ℝ))
    (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u):
    0≤average (sample w 6) (fun u=>mark (dropSite (dropSite u))*
      ∑ j,(r.prices j:ℝ)*(((anchorNumerator j (decide (E (u 0) (u 4))) (decide (u 4∈S))
        (decide (E (u 0) (u 5))) (decide (u 5∈S)) (decide (E (u 4) (u 5))):ℤ):ℝ)/80000)):=by
  simp only [AnchorPrice.check,decide_eq_true_eq] at ok
  have high : (r.hi:ℝ)≤1/2:=by
    have bound : (r.hi:ℝ)≤((1/2:ℚ):ℝ):=Rat.cast_le.mpr ok.2.1
    norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at bound
    exact bound
  have price (j : Fin 6): (r.prices j:ℝ)=anchorCoeff (rootMenu r.lo r.hi r.choice).1 (rootMenu r.lo r.hi r.choice).2 j:=by
    rw [ok.2.2 j];exact anchor_menu_cast _ _ _ _
  have bill:=anchored_menu_rows E S w hw bad (Rat.cast_nonneg.mpr ok.1) lo hi high r.choice mark non
  simpa only [price,anchor_price_units,matrixOf,decide_eq_true_eq] using bill
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.anchor_price_units
#print axioms SparseHalfSuite.ColoredCuts.anchor_menu_cast
#print axioms SparseHalfSuite.ColoredCuts.AnchorPrice.physical
