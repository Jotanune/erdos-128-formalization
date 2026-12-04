import Inertia_PetersenInterface
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

/-- With a bipartition on pieces the physical energy splits into the two
internal bills and the single, unoriented sum of the crossing panels. -/
theorem bipartite_hand_bill (A : M ((I⊕J)×Fin 10)) (sy : symm A)
    (diagonal : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t)
    (left : ∀ (i k : I),i≠k → ∀ s t,A (Sum.inl i,s) (Sum.inl k,t)=0)
    (right : ∀ (j k : J),j≠k → ∀ s t,A (Sum.inr j,s) (Sum.inr k,t)=0)
    (p : V I) (q : V J) (u : I→Fin 60) (v : J→Fin 60) :
    let w := Sum.elim p q
    let g := Sum.elim (fun i=>hand (u i)) (fun j=>hand (v j))
    100*energy A (pieceDraw w g) =
      2*(∑ i,p i^2)+2*(∑ j,q j^2)+∑ i,∑ j,p i*q j*interfaceCost (fun s t=>A (Sum.inl i,s) (Sum.inr j,t)) (hand (u i)) (hand (v j)) := by
  intro w g
  let C i j := interfaceCost (fun s t=>A (Sum.inl i,s) (Sum.inr j,t)) (hand (u i)) (hand (v j))
  have diag (i : I⊕J) : panel A g i i=4 := by
    unfold panel;simp_rw [diagonal]
    cases i with
    | inl i => exact hand_internal (u i)
    | inr j => exact hand_internal (v j)
  have L (i k : I) (ne : i≠k) : panel A g (Sum.inl i) (Sum.inl k)=0 := by simp [panel,left i k ne]
  have R (i k : J) (ne : i≠k) : panel A g (Sum.inr i) (Sum.inr k)=0 := by simp [panel,right i k ne]
  have forward i j : panel A g (Sum.inl i) (Sum.inr j)=C i j := rfl
  have reverse i j : panel A g (Sum.inr j) (Sum.inl i)=C i j := by
    unfold panel C interfaceCost;rw [sum_comm]
    apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _
    rw [sy];change A (Sum.inl i,s) (Sum.inr j,t)*hand (v j) t*hand (u i) s=_;ring
  have ld i : (∑ k,p i*p k*panel A g (.inl i) (.inl k))=4*p i^2 := by
    rw [sum_eq_single i (fun k _ ne=>by rw [L i k ne.symm,mul_zero]) (by simp),diag];ring
  have rd j : (∑ k,q j*q k*panel A g (.inr j) (.inr k))=4*q j^2 := by
    rw [sum_eq_single j (fun k _ ne=>by rw [R j k ne.symm,mul_zero]) (by simp),diag];ring
  have cross : (∑ j,∑ i,q j*p i*C i j)=∑ i,∑ j,p i*q j*C i j := by
    rw [sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  rw [piece_bill,Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, w,Sum.elim_inl,Sum.elim_inr,ld,rd,forward,reverse,
    sum_add_distrib,←mul_sum,cross]
  change ((4*(∑ i,p i^2)+∑ i,∑ j,p i*q j*C i j)+((∑ i,∑ j,p i*q j*C i j)+4*(∑ j,q j^2)))/2=_
  dsimp only [C];ring
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.bipartite_hand_bill
