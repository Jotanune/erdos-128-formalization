import Inertia_BaseSchur
import Inertia_LongCycle
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open CycleIndex
noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

theorem mixed_push (A : M K) (φ : I→K) (ψ : J→K) (x : V I) (y : V J) :
    form A (push φ x) (push ψ y)=mixed (fun i j=>A (φ i) (ψ j)) x y := by
  unfold form;rw [push_test]
  apply sum_congr rfl;intro i _
  congr 1;unfold row image
  simpa only [mul_comm] using push_test ψ y (A (φ i))

theorem embedded_index (A : M K) (sy : symm A) (φ : I→K) (ψ : J→K)
    (d : ℕ) (index : IndexAtMost d (fun x=>form A x x)) :
    IndexAtMost d (blockValue (fun i j=>A (φ i) (φ j)) (fun i j=>A (φ i) (ψ j)) (fun i j=>A (ψ i) (ψ j))) := by
  let L : (V I×V J)→ₗ[ℝ]V K := (pushLinear φ).comp (LinearMap.fst ℝ (V I) (V J))+
    (pushLinear ψ).comp (LinearMap.snd ℝ (V I) (V J))
  have bill (x : V I×V J) : form A (L x) (L x)=
      blockValue (fun i j=>A (φ i) (φ j)) (fun i j=>A (φ i) (ψ j)) (fun i j=>A (ψ i) (ψ j)) x := by
    let a := push φ x.1
    let b := push ψ x.2
    have eq : L x=fun i=>1*a i+1*b i := by funext i;simp [L,pushLinear,a,b]
    rw [eq,form_add_left,form_add_right,form_add_right,form_symm sy b a]
    unfold blockValue
    dsimp only [a,b]
    rw [mixed_push,mixed_push,mixed_push]
    change 1*(1*form _ x.1 x.1+1*mixed _ x.1 x.2)+1*(1*mixed _ x.1 x.2+1*form _ x.2 x.2)=_
    ring
  rintro ⟨neg,strict⟩
  apply index
  refine ⟨L.comp neg,fun u nonzero=>?_⟩
  exact (bill _).trans_lt (strict u nonzero)

theorem graph_contacts (e : Extension) (A : M K) (sy : symm A) (φ : e.vertices→K)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) :
    let R i j := A (φ i) j
    PSD (fun i j=>A i j-correction R (product (invReal e) R) i j) := by
  have b := embedded_index A sy φ (id:K→K) 3 index
  rw [show (fun i j=>A (φ i) (φ j))=baseReal e from funext (fun i=>funext (base i))] at b
  exact actual_schur e _ _ b
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.mixed_push
#print axioms SparseHalfSuite.Schur.embedded_index
#print axioms SparseHalfSuite.Schur.graph_contacts
