import Main_SignatureSelectors
import Rigidity_ParityModel
open Finset R3Spectral
namespace SparseHalfSuite.Signatures
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem cloned_occupancy (φ : I→J) (E : J→J→Bool) (w : V I) {n : ℕ} (a : Fin n→I) (p : (Fin n→Bool)→ℝ) :
    push φ (occupied (fun i j=>E (φ i) (φ j)) w a p)=occupied E (push φ w) (φ ∘ a) p := by
  funext j
  change (∑ i,if φ i=j then w i*p (fun k=>E (φ (a k)) (φ i)) else 0)=
    (∑ i,if φ i=j then w i else 0)*p (fun k=>E (φ (a k)) j)
  rw [sum_mul]
  apply sum_congr rfl;intro i _
  by_cases hit:φ i=j <;> simp [hit]

theorem clone_invariance (φ : I→J) (onto : Function.Surjective φ) (A : M J) (E : J→J→Bool) (w : V I) (n : ℕ) :
    minimum (fun i j=>A (φ i) (φ j)) (fun i j=>E (φ i) (φ j)) w n=minimum A E (push φ w) n := by
  classical
  apply congrArg sInf
  ext z
  constructor
  · rintro ⟨a,p,pos,mass,fee⟩
    refine ⟨φ ∘ a,p,pos,?_,?_⟩
    · rw [←cloned_occupancy,push_mass];exact mass
    · rw [←cloned_occupancy,push_energy];exact fee
  · rintro ⟨b,p,pos,mass,fee⟩
    choose a eq using fun k=>onto (b k)
    have lift : φ ∘ a=b:=funext eq
    have occ:=cloned_occupancy φ E w a p
    rw [lift] at occ
    exact ⟨a,p,pos,(push_mass φ _).symm.trans ((congrArg (fun v : V J=>∑ j,v j) occ).trans mass),
      fee.trans ((congrArg (energy A) occ.symm).trans (push_energy φ A _))⟩

/-- The quotient sites have different neighbourhoods and each has a preimage.
Referencing one clone of every quotient site realizes the unrestricted minimum. -/
theorem twin_saturation [Nonempty J] (φ : I→J) (onto : Function.Surjective φ) (A : M J) (E : J→J→Bool)
    (distinct : Function.Injective (fun j i=>E i j)) {w : V I} (hw : capacities w) :
    minimum (fun i j=>A (φ i) (φ j)) (fun i j=>E (φ i) (φ j)) w (Fintype.card J)=
    beta (fun i j=>A (φ i) (φ j)) w := by
  classical
  let a:=(Fintype.equivFin J).symm
  have separate : Function.Injective (signature E a):=by
    intro i j eq;apply distinct;funext u
    obtain ⟨k,rfl⟩:=a.surjective u
    exact congrFun eq k
  rw [clone_invariance φ onto,ParityModel.complete_pullback φ A hw]
  exact separating_references A E (push_capacity φ hw) a separate
end
end SparseHalfSuite.Signatures
#print axioms SparseHalfSuite.Signatures.cloned_occupancy
#print axioms SparseHalfSuite.Signatures.clone_invariance
#print axioms SparseHalfSuite.Signatures.twin_saturation
