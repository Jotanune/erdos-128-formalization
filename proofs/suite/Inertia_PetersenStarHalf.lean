import Inertia_PetersenStarChoice
import Inertia_PetersenStarBill
import Inertia_PetersenModels
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem star_half (table : CubicPanelCensus) {A : M ((Unit⊕J)×Fin 10)}
    {E : (Unit⊕J)→(Unit⊕J)→Prop} (model : Completed A E)
    (away : ∀ j k : J,¬E (.inr j) (.inr k)) {p : V (Unit⊕J)} (hp : capacities p) :
    goodHands A p := by
  classical
  choose C allowed coeff using fun j : J=>single_panel model (i:=.inl ()) (j:=.inr j) (by simp)
  let a := p (.inl ())
  let b j := p (.inr j)
  obtain ⟨i,v,five,paid⟩ := star_choice table C allowed a b (hp.1 _) (fun j=>hp.1 _)
  let g := Sum.elim (fun _ : Unit=>hand i) v
  refine ⟨g,?_,?_⟩
  · intro j;cases j with
    | inl z => exact hand_five i
    | inr j => exact five j
  have eq : Sum.elim (fun _ : Unit=>a) b=p := by funext z;cases z with
    | inl u => cases u;rfl
    | inr j => rfl
  have total : a+(∑ j,b j)=1 := by simpa [Fintype.sum_sum_type,a,b] using hp.2
  rw [total] at paid
  have x := star_bill A model.symmetric model.diagonal (fun j k ne=>model.absent _ _
    (fun h=>ne (Sum.inr.inj h)) (away j k)) a b i v
  dsimp only at x
  have panelEq j : (fun s t=>A (Sum.inl (),s) (Sum.inr j,t))=panelMatrix (C j) :=
    funext fun s=>funext fun t=>coeff j s t
  simp_rw [panelEq,eq] at x
  change _≤1/50
  linarith only [x,paid]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.star_half
