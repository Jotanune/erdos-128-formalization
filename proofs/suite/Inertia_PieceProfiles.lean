import Main_Complement
import Inertia_SplitLaw
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FormalMedian Cuts
noncomputable section
variable {I : Type} [Fintype I]

def pieceWeight (p : V I) (x : I×Fin 10) := p x.1/10
def pieceDraw (p : V I) (g : I→V (Fin 10)) (x : I×Fin 10) := p x.1*g x.1 x.2/10
def Five (v : V (Fin 10)) : Prop := (∀ s,v s=0 ∨ v s=1) ∧ (∑ s,v s)=5
def panel (A : M (I×Fin 10)) (g : I→V (Fin 10)) (i j : I) :=
  ∑ s,∑ t,A (i,s) (j,t)*g i s*g j t

omit [Fintype I] in theorem five_complement {g : V (Fin 10)} (h : Five g) : Five (fun s=>1-g s) := by
  refine ⟨fun s=>?_,?_⟩
  · rcases h.1 s with z|o <;> simp [*]
  · rw [sum_sub_distrib,h.2];norm_num

theorem piece_half {p : V I} (hp : capacities p) {g : I→V (Fin 10)} (five : ∀ i,Five (g i)) :
    pieceDraw p g∈halves (pieceWeight p) := by
  refine ⟨fun x=>?_,?_⟩
  · rcases (five x.1).1 x.2 with h|h <;> simp [pieceDraw,pieceWeight,h,div_nonneg (hp.1 _) (by norm_num: (0:ℝ)≤10)]
  · rw [Fintype.sum_prod_type]
    have rule (i : I) : (∑ s,pieceDraw p g (i,s))=p i/2 := by
      simp only [pieceDraw,div_eq_mul_inv,←sum_mul,←mul_sum,(five i).2];ring
    simp_rw [rule];simp only [div_eq_mul_inv,←sum_mul,hp.2]

theorem piece_bill (A : M (I×Fin 10)) (p : V I) (g : I→V (Fin 10)) :
    100 * energy A (pieceDraw p g) = (∑ i,∑ j,p i*p j*panel A g i j)/2 := by
  unfold energy R4Rounding.cost form row
  simp only [Fintype.sum_prod_type,pieceDraw,panel]
  have rewriteOne (i : I) (s : Fin 10) (j : I) (t : Fin 10) :
      100*(p i*g i s/10*(A (i,s) (j,t)*(p j*g j t/10))) =
        p i*p j*(A (i,s) (j,t)*g i s*g j t) := by ring
  simp_rw [Finset.mul_sum]
  have swap (i : I) : (∑ s : Fin 10,∑ j : I,∑ t : Fin 10,
        100*(p i*g i s/10*(A (i,s) (j,t)*(p j*g j t/10)))) =
      ∑ j : I,∑ s : Fin 10,∑ t : Fin 10,p i*p j*(A (i,s) (j,t)*g i s*g j t) := by
    simp_rw [rewriteOne];rw [sum_comm]
  rw [←mul_div_assoc];simp_rw [Finset.mul_sum,swap]

theorem piece_complement (A : M (I×Fin 10)) (sy : symm A) (p : V I) (g : I→V (Fin 10))
    (five : ∀ i,Five (g i)) (d : V I) (degree : ∀ i s,row A (pieceWeight p) (i,s)=d i) :
    energy A (pieceDraw p g)=energy A (pieceDraw p (fun i s=>1-g i s)) := by
  classical
  have inv x : pieceWeight p x-pieceDraw p g x=pieceDraw p (fun i s=>1-g i s) x := by
    dsimp [pieceDraw,pieceWeight];ring
  have eq := complementary_price A sy (pieceWeight p) (pieceDraw p g)
  simp_rw [inv] at eq
  have sum (i : I) : (∑ s : Fin 10,d i*(pieceDraw p g (i,s)-pieceWeight p (i,s)/2))=0 := by
    simp only [← mul_sum,sum_sub_distrib,pieceDraw,pieceWeight,div_eq_mul_inv,← sum_mul,← mul_sum,(five i).2]
    simp;ring_nf;simp
  unfold price at eq
  rw [Fintype.sum_prod_type] at eq
  simp_rw [degree,sum] at eq
  simpa using sub_eq_zero.mp (eq.trans (by simp))

end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.five_complement
#print axioms SparseHalfSuite.PetersenPieces.piece_half
#print axioms SparseHalfSuite.PetersenPieces.piece_bill
#print axioms SparseHalfSuite.PetersenPieces.piece_complement
