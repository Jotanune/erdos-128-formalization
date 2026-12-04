import Main_ColoredRootMenu
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
noncomputable section

def anchorBasis : Fin 6→ℝ×ℝ:=![(0,0),(1,0),(0,1),(1,1),(1/2,0),(0,1/2)]
def anchorCoeff (a b : ℝ) : Fin 6→ℝ:=![1-3*a-3*b+2*a^2+2*b^2+a*b,2*a^2-a-a*b,
    2*b^2-b-a*b,a*b,4*a-4*a^2,4*b-4*b^2]
def anchorOccupancy (neighbor first : Bool) (a b : ℝ):=
  if neighbor then 1 else if first then a else b

theorem interpolate_anchor (a b : ℝ) (N₁ X₁ N₂ X₂ : Bool) :
    (∑ j,anchorCoeff a b j*(anchorOccupancy N₁ X₁ (anchorBasis j).1 (anchorBasis j).2)*
      (anchorOccupancy N₂ X₂ (anchorBasis j).1 (anchorBasis j).2))=
    anchorOccupancy N₁ X₁ a b*anchorOccupancy N₂ X₂ a b := by
  cases N₁ <;> cases X₁ <;> cases N₂ <;> cases X₂ <;>
    norm_num [Fin.sum_univ_succ,anchorCoeff,anchorBasis,anchorOccupancy] <;> ring

/-- All six basis columns represent the same raw anchored quadratic. An
individual coefficient may be negative; the interpolated occupation is feasible. -/
theorem interpolated_bill (a b edge T : ℝ) (N₁ X₁ N₂ X₂ : Bool) :
    (∑ j,anchorCoeff a b j*((edge/2-4*T)*anchorOccupancy N₁ X₁ (anchorBasis j).1 (anchorBasis j).2*
      anchorOccupancy N₂ X₂ (anchorBasis j).1 (anchorBasis j).2))=
    (edge/2-4*T)*anchorOccupancy N₁ X₁ a b*anchorOccupancy N₂ X₂ a b := by
  calc
    _=(edge/2-4*T)*∑ j,anchorCoeff a b j*anchorOccupancy N₁ X₁ (anchorBasis j).1 (anchorBasis j).2*
        anchorOccupancy N₂ X₂ (anchorBasis j).1 (anchorBasis j).2:=by
          rw [mul_sum];apply sum_congr rfl;intro j _;ring
    _=_:=by rw [interpolate_anchor];ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.interpolate_anchor
#print axioms SparseHalfSuite.ColoredCuts.interpolated_bill
