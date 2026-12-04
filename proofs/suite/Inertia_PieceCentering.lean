import Inertia_PieceProfiles

open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open PentagonGluing Cuts
noncomputable section
variable {I : Type} [Fintype I]

def oriented (p : V I) (g : I→V (Fin 10)) (b : Bool) :=
  pieceDraw p (if b then g else fun i s=>1-g i s)

theorem weighted_piece_degree (A : M (I×Fin 10)) (p : V I) (d : M I)
    (regular : ∀ i j s,(∑ t,A (i,s) (j,t))=d i j) (i : I) (s : Fin 10) :
    row A (pieceWeight p) (i,s)=(∑ j,d i j*p j)/10 := by
  unfold row;rw [Fintype.sum_prod_type]
  simp only [pieceWeight,div_eq_mul_inv,←mul_assoc,←sum_mul,regular]

theorem centered_piece_witness (A : M (I×Fin 10)) (sy : symm A) {p : V I} (hp : capacities p)
    (d : M I) (regular : ∀ i j s,(∑ t,A (i,s) (j,t))=d i j)
    (g : I→V (Fin 10)) (five : ∀ i,Five (g i)) (paid : energy A (pieceDraw p g)≤1/50) :
    capacities (fun _ : Bool=>(1/2:ℝ)) ∧
    Centered A (pieceWeight p) (fun _ : Bool=>1/2) (oriented p g) := by
  have inv := piece_complement A sy p g five _ (weighted_piece_degree A p d regular)
  have both (i : I×Fin 10) : pieceDraw p g i+pieceDraw p (fun j s=>1-g j s) i=pieceWeight p i := by
    dsimp [pieceDraw,pieceWeight];ring
  refine ⟨⟨fun _=>by norm_num,by norm_num [Fintype.sum_bool]⟩,?_,?_,?_⟩
  · intro b;cases b
    · exact piece_half hp (fun i=>five_complement (five i))
    · exact piece_half hp five
  · intro i
    change (∑ b : Bool,(1/2:ℝ)*oriented p g b i)=_
    simp only [Fintype.sum_bool,oriented,Bool.false_eq_true,if_false,if_true]
    linarith only [both i]
  · change (∑ b : Bool,(1/2:ℝ)*energy A (oriented p g b))≤_
    simp only [Fintype.sum_bool,oriented,Bool.false_eq_true,if_false,if_true]
    linarith
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.weighted_piece_degree
#print axioms SparseHalfSuite.PetersenPieces.centered_piece_witness
