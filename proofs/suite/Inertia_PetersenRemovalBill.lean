import Inertia_PetersenModels
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {J : Type} [Fintype J]

/-- Splitting off one Petersen piece counts its internal edges once, the
residual energy at its original scale, and each incident panel only once. -/
theorem removal_bill (A : M ((Unit⊕J)×Fin 10)) (sy : symm A)
    (diag : ∀ s t,A (.inl (),s) (.inl (),t)=realMatrix Petersen.adjacent s t)
    (a d : ℝ) (q : V J) (i : Fin 60) (v : J→V (Fin 10)) :
    let w := Sum.elim (fun _ : Unit=>a) (fun j=>d*q j)
    let g := Sum.elim (fun _ : Unit=>hand i) v
    100*energy A (pieceDraw w g) = 2*a^2+
      d^2*(100*energy (pullPanels Sum.inr A) (pieceDraw q v))+
      ∑ j,a*(d*q j)*interfaceCost (fun s t=>A (.inl (),s) (.inr j,t)) (hand i) (v j) := by
  intro w g
  let c j := interfaceCost (fun s t=>A (Sum.inl (),s) (Sum.inr j,t)) (hand i) (v j)
  let f j k := q j*q k*panel (pullPanels Sum.inr A) v j k
  have root : panel A g (.inl ()) (.inl ())=4 := by unfold panel;simp_rw [diag];exact hand_internal i
  have left j : panel A g (.inl ()) (.inr j)=c j := rfl
  have right j : panel A g (.inr j) (.inl ())=c j := by
    unfold panel c interfaceCost;rw [sum_comm]
    apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _
    rw [sy];change A (Sum.inl (),s) (Sum.inr j,t)*v j t*hand i s=_;ring
  have inner j k : d*q j*(d*q k)*panel A g (.inr j) (.inr k)=d^2*f j k := by
    change d*q j*(d*q k)*panel (pullPanels Sum.inr A) v j k=d^2*(q j*q k*panel (pullPanels Sum.inr A) v j k);ring
  have flip j : d*q j*a*c j=a*(d*q j)*c j := by ring
  have rest := piece_bill (pullPanels Sum.inr A) q v
  change 100*_= (∑ j,∑ k,f j k)/2 at rest
  rw [piece_bill,Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,w,Sum.elim_inl,Sum.elim_inr,
    show (default : Unit)=() from rfl,root,left,right,inner,flip,sum_add_distrib,←mul_sum]
  change ((a*a*4+∑ j,a*(d*q j)*c j)+((∑ j,a*(d*q j)*c j)+d^2*∑ j,∑ k,f j k))/2=
    2*a^2+d^2*(100*energy _ _)+(∑ j,a*(d*q j)*c j)
  rw [rest];ring
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.removal_bill
