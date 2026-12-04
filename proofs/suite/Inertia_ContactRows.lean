import Inertia_EmbeddedBlock
import R4_Graph
open Finset R3Spectral
namespace SparseHalfSuite.Schur
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem correction_symmetric (T : M I) (sy : symm T) (R : I→J→ℝ) :
    symm (correction R (product T R)) := by
  intro i j
  unfold correction product
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  rw [sy b a];ring

theorem zero_diagonal {S : M J} (sy : symm S) (ps : PSD S) {i : J} (z : S i i=0) :
    ∀ j,S j i=0 := by
  have vanish : form S (atom i) (atom i)=0 := by simp [atom_row,row,atom,mul_ite,z]
  intro j
  have col := Regular.psd_null sy ps vanish j
  simpa [row,atom,mul_ite] using col

theorem rows_of_residual (A : M J) (tf : R4Sphere.TF A) (φ : I→J) (T : M I) (st : symm T)
    (ps : let R p j := A (φ p) j
          PSD (fun i j=>A i j-correction R (product T R) i j)) :
    (∀ i,(∀ p,A (φ p) i=0) → ∀ t,A t i=0) ∧
    (∀ i j,(∀ p,A (φ p) i=A (φ p) j) → (∃ p,A (φ p) i=1) → ∀ t,A t i=A t j) := by
  let R (p : I) (i : J) := A (φ p) i
  let K := correction R (product T R)
  have sk := correction_symmetric T st R
  change symm K at sk
  change PSD (fun i j=>A i j-K i j) at ps
  have sym : symm (fun i j=>A i j-K i j) := fun i j=>congrArg₂ (·-·) (tf.symmetry i j) (sk i j)
  constructor
  · intro i z t
    have kz j : K j i=0 := by simp [K,correction,product,R,z]
    have diag : A i i-K i i=0 := by rw [tf.diagonal,kz];ring
    have v := zero_diagonal sym ps diag t
    change A t i-K t i=0 at v
    simpa [kz] using v
  · intro i j same shared
    obtain ⟨p,edge⟩ := shared
    have both : A (φ p) j=1 := (same p).symm.trans edge
    have tri := tf.triangle i j (φ p)
    rw [tf.symmetry j (φ p),both,edge] at tri
    have miss : A i j=0 := by simpa using tri
    have kc t : K t i=K t j := by simp [K,correction,product,R,same]
    exact equal_contacts tf.symmetry sk (tf.diagonal i) (tf.diagonal j) miss kc ps

theorem contact_rows (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) :
    (∀ i,(∀ p,A (φ p) i=0) → ∀ t,A t i=0) ∧
    (∀ i j,(∀ p,A (φ p) i=A (φ p) j) → (∃ p,A (φ p) i=1) → ∀ t,A t i=A t j) := by
  exact rows_of_residual A tf φ (invReal e)
    (fun i j=>by unfold invReal;rw [(symmetric_table e i j).2]) (graph_contacts e A tf.symmetry φ base index)
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.correction_symmetric
#print axioms SparseHalfSuite.Schur.zero_diagonal
#print axioms SparseHalfSuite.Schur.rows_of_residual
#print axioms SparseHalfSuite.Schur.contact_rows
