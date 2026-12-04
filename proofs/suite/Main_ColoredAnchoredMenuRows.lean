import Main_ColoredMenuInterpolation
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem anchored_menu_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w) {T : ℝ}
    (bad : T≤beta (matrixOf E) w) {lo hi : ℝ} (low : 0≤lo) (fromLo : lo≤value w S)
    (toHi : value w S≤hi) (high : hi≤1/2) (sel : Fin 4) (mark : V (Fin 4→I)) (non : ∀ u,0≤mark u) :
    let a:=(rootMenu lo hi sel).1
    let b:=(rootMenu lo hi sel).2
    let k (u : Fin 6→I) (i : Fin 6) (j : Fin 6):=
      anchorOccupancy (decide (E (u 0) (u i))) (decide (u i∈S)) (anchorBasis j).1 (anchorBasis j).2
    0≤average (sample w 6) (fun u=>mark (dropSite (dropSite u))*
      ∑ j,anchorCoeff a b j*((matrixOf E (u 4) (u 5)/2-4*T)*k u 4 j*k u 5 j)) := by
  intro a b k
  let occ (u : Fin 4→I) i:=if E (u 0) i then (1:ℝ) else if i∈S then a else b
  have room (u : Fin 4→I) : (∀ i,0≤occ u i ∧ occ u i≤1) ∧ 1/2≤average w (occ u):=
    rooted_background E S w hw (u 0) low fromLo toHi high sel
  have pay:=root_half_row (matrixOf E) w hw bad occ (fun u=>(room u).1) (fun u=>(room u).2) mark non
  have coef (u : Fin 6→I): (∑ j,anchorCoeff a b j*((matrixOf E (u 4) (u 5)/2-4*T)*k u 4 j*k u 5 j))=
      (matrixOf E (u 4) (u 5)/2-4*T)*occ (dropSite (dropSite u)) (u 4)*occ (dropSite (dropSite u)) (u 5) := by
    have e:=interpolated_bill a b (matrixOf E (u 4) (u 5)) T (decide (E (u 0) (u 4))) (decide (u 4∈S))
                                                            (decide (E (u 0) (u 5))) (decide (u 5∈S))
    simpa only [k,anchorOccupancy,decide_eq_true_eq,occ,dropSite] using e
  simp_rw [coef]
  exact pay
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.anchored_menu_rows
