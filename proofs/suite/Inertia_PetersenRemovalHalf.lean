import Inertia_PetersenRemovalBill
import Inertia_PetersenRootDraw
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts PentagonGluing
noncomputable section
variable {J : Type} [Fintype J]

theorem removal_half {A : M ((Unit⊕J)×Fin 10)} {E : (Unit⊕J)→(Unit⊕J)→Prop} [DecidableRel E]
    (model : Completed A E) {w : V (Unit⊕J)} (law : capacities w) (a : ℝ) (root : w (.inl ())=a)
    (d : ℝ) (total : a+d=1) (q : V J) (renorm : ∀ j,d*q j=w (.inr j))
    (light : (∑ j,if E (.inl ()) (.inr j) then w (.inr j) else 0)≤(8/15)*d)
    (rest : goodHands (pullPanels Sum.inr A) q) : goodHands A w := by
  obtain ⟨v,five,paid⟩ := rest
  let c j := fun s t=>A (Sum.inl (),s) (Sum.inr j,t)
  let drow j : ℝ := if E (.inl ()) (.inr j) then 3 else 0
  have cols j t : (∑ s,c j s t)=drow j := by
    by_cases edge : E (.inl ()) (.inr j)
    · obtain ⟨C,cubic,coeff⟩ := model.present _ _ edge
      change (∑ s,A _ _)=_;simp_rw [coeff];rw [show drow j=3 from if_pos edge]
      change (∑ s,(panelBits C s t:ℝ))=3;exact_mod_cast cubic.2.1 t
    · simp [c,drow,model.absent _ _ (by simp : (Sum.inl () : Unit⊕J)≠.inr j) edge,edge]
  let cross i := ∑ j,w (.inr j)*interfaceCost (c j) (hand i) (v j)
  have mean : average uniformHand cross=(15/2)*(∑ j,if E (.inl ()) (.inr j) then w (.inr j) else 0) := by
    change average uniformHand (fun i=>∑ j,w (.inr j)*interfaceCost (c j) (hand i) (v j))=_
    rw [avg_sum];simp_rw [avg_scale,fun j=>uniform_interface (c j) (v j) (five j) (cols j)]
    rw [mul_sum];apply sum_congr rfl;intro j _
    by_cases e : E (.inl ()) (.inr j)
    · simp [drow,e];ring
    · simp [drow,e]
  obtain ⟨i,small⟩ := minimum_draw uniformHand cross uniform_hand_law
  rw [mean] at small
  have bound : cross i≤4*d := by linarith only [small,light]
  let g := Sum.elim (fun _ : Unit=>hand i) v
  refine ⟨g,?_,?_⟩
  · intro j;cases j with
    | inl z => exact hand_five i
    | inr j => exact five j
  have eq : Sum.elim (fun _ : Unit=>a) (fun j=>d*q j)=w := by
    funext j;cases j with
    | inl u => cases u;exact root.symm
    | inr j => exact renorm j
  have bill := removal_bill A model.symmetric (model.diagonal (.inl ())) a d q i v
  dsimp only at bill;rw [eq] at bill
  have same j : a*(d*q j)*interfaceCost (c j) (hand i) (v j)=a*(w (.inr j)*interfaceCost (c j) (hand i) (v j)) := by rw [renorm];ring
  change 100*energy A (pieceDraw w g)=2*a^2+d^2*(100*energy _ _)+
    ∑ j,a*(d*q j)*interfaceCost (c j) (hand i) (v j) at bill
  simp_rw [same,←mul_sum] at bill
  have an := root ▸ law.1 (.inl ())
  have rb := mul_le_mul_of_nonneg_left paid (sq_nonneg d)
  have cb := mul_le_mul_of_nonneg_left bound (show 0≤a from an)
  change 100*energy A (pieceDraw w g)=2*a^2+d^2*(100*energy _ _)+a*cross i at bill
  nlinarith only [bill,rb,cb,congrArg (fun z : ℝ=>z^2) total]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.removal_half
