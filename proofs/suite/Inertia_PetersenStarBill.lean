import Inertia_PetersenLightLeaf
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {J : Type} [Fintype J]

theorem star_bill (A : M ((Unit⊕J)×Fin 10)) (sy : symm A)
    (diag : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t)
    (away : ∀ (i k : J),i≠k → ∀ s t,A (Sum.inr i,s) (Sum.inr k,t)=0)
    (a : ℝ) (b : V J) (i : Fin 60) (v : J→V (Fin 10)) :
    let w := Sum.elim (fun _ : Unit=>a) b
    let g := Sum.elim (fun _ : Unit=>hand i) v
    100*energy A (pieceDraw w g) = 2*a^2+
      ∑ j,leafBill (fun s t=>A (Sum.inl (),s) (Sum.inr j,t)) a (b j) i (v j) := by
  intro w g
  let c j := interfaceCost (fun s t=>A (Sum.inl (),s) (Sum.inr j,t)) (hand i) (v j)
  have root : panel A g (.inl ()) (.inl ())=4 := by unfold panel;simp_rw [diag];exact hand_internal i
  have leaf j : panel A g (.inr j) (.inr j)=2*interior (v j) := by
    unfold panel;simp_rw [diag];change interfaceCost _ (v j) (v j)=2*(interfaceCost _ (v j) (v j)/2);ring
  have left j : panel A g (.inl ()) (.inr j)=c j := rfl
  have right j : panel A g (.inr j) (.inl ())=c j := by
    unfold panel c interfaceCost;rw [sum_comm]
    apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _
    rw [sy];change A (Sum.inl (),s) (Sum.inr j,t)*v j t*hand i s=_;ring
  have self j : (∑ k,b j*b k*panel A g (.inr j) (.inr k))=b j*b j*(2*interior (v j)) := by
    rw [sum_eq_single j (fun k _ nk=>by simp [panel,away j k nk.symm]) (by simp),leaf]
  have align j : b j*a*c j=a*b j*c j := by ring
  have two j : b j*b j*(2*interior (v j))=2*((b j)^2*interior (v j)) := by ring
  rw [piece_bill,Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique, w,Sum.elim_inl,Sum.elim_inr,
    show (default : Unit)=() from rfl,root,leaf,left,right,self,align,two,sum_add_distrib,←mul_sum]
  change ((a*a*4+∑ j,a*b j*c j)+((∑ j,a*b j*c j)+2*∑ j,(b j)^2*interior (v j)))/2=
    2*a^2+∑ j,(a*b j*c j+(b j)^2*interior (v j))
  rw [sum_add_distrib];ring
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.star_bill
