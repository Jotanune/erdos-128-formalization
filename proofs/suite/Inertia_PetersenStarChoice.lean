import Inertia_PetersenDominantLeaf
import Inertia_PetersenStarCredit
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts PentagonGluing
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Every Petersen star admits a single choice of a five-set on each
piece. The finite input describes only integer costs on a single panel. -/
theorem star_choice (table : CubicPanelCensus) (C : J→Fin 10→Fin 10→Bool)
    (allowed : ∀ j,CubicPanel (C j) ∨ ∀ s t,C j s t=false) (a : ℝ) (b : V J)
    (an : 0≤a) (bn : ∀ j,0≤b j) :
    ∃ (i : Fin 60) (v : J→V (Fin 10)),(∀ j,Five (v j)) ∧
       2*a^2+(∑ j,leafBill (panelMatrix (C j)) a (b j) i (v j))≤2*(a+∑ j,b j)^2 := by
  classical
  let H := univ.filter (fun j=>a<6*b j ∧ ¬pointFour (C j))
  have mem j : j∈H ↔ a<6*b j ∧ ¬pointFour (C j) := by simp [H]
  rcases star_credit b bn a H (fun j h=>((mem j).mp h).1) with credit|⟨j,hj,dom⟩
  · choose pick five cap using fun j=>leaf_response table (C j) (allowed j) an (bn j)
    let bill i := ∑ j,leafBill (panelMatrix (C j)) a (b j) i (pick j i)
    obtain ⟨i,low⟩ := minimum_draw uniformHand bill uniform_hand_law
    change bill i≤average uniformHand (fun i=>∑ j,leafBill (panelMatrix (C j)) a (b j) i (pick j i)) at low
    rw [avg_sum] at low
    have sum := sum_le_sum (s:=univ) (fun j _=>cap j)
    have rebate : (∑ j,if a<6*b j ∧ ¬pointFour (C j) then a*b j/5 else 0)=a*(∑ j∈H,b j)/5 := by
      rw [←sum_filter];change (∑ j∈H,a*b j/5)=_;simp only [div_eq_mul_inv,←sum_mul,←mul_sum]
    simp only [sum_add_distrib,←mul_sum,rebate] at sum
    refine ⟨i,fun j=>pick j i,fun j=>five j i,?_⟩
    change 2*a^2+bill i≤_
    linarith only [low,sum,credit]
  · exact dominant_leaf table C allowed a b an bn j ((mem j).mp hj).2 dom
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.star_choice
