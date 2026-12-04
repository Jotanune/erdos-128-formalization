import Inertia_ContactOrder
import Inertia_Width
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Minimum PathStructure TreeBags
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem same_mask_rows (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) {i j : J} (eq : mask e A φ i=mask e A φ j) :
    ∀ t,A t i=A t j := by
  obtain ⟨zero,twins⟩ := contact_rows e A tf φ base index
  have same (p : e.vertices) : A (φ p) i=A (φ p) j := by
    have equiv : A (φ p) i=1 ↔ A (φ p) j=1 :=
      (mask_spec e A φ i p).symm.trans (eq ▸ mask_spec e A φ j p)
    rcases tf.entries (φ p) i with h|h
    · have h' := (tf.entries (φ p) j).resolve_right (fun k=>by have := equiv.mpr k;linarith)
      exact h.trans h'.symm
    · exact h.trans (equiv.mp h).symm
  by_cases touch : ∃ p,A (φ p) i=1
  · exact twins i j same touch
  · have absent (p : e.vertices) := (tf.entries (φ p) i).resolve_right (fun k=>touch ⟨p,k⟩)
    intro t;rw [zero i absent t,zero j (fun p=>(same p).symm.trans (absent p)) t]

theorem small_host_from_block (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) (hosts : SmallHostBound)
    {w : V J} (hw : capacities w) : beta A w≤1/50 := by
  classical
  let m := mask e A φ
  let S := univ.image m
  let lab (v : J) : S := ⟨m v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  have present (s : S) : ∃ v,m v=s.val := (mem_image.mp s.property).imp (fun _ h=>h.2)
  let rep (s : S) := (present s).choose
  have same (j t : J) : A t (rep (lab j))=A t j :=
    same_mask_rows e A tf φ base index (present (lab j)).choose_spec t
  let F (i j : S) := A (rep i) (rep j)=1
  letI : DecidableRel F := Classical.decRel _
  have sy : Symmetric F := fun _ _ h=>(tf.symmetry _ _).trans h
  have ir : Irreflexive F := by intro i h;change A (rep i) (rep i)=1 at h;rw [tf.diagonal] at h;norm_num at h
  have tris : TriangleFree F := by
    intro i j k ij jk ki
    have z := tf.triangle (rep i) (rep j) (rep k)
    change A (rep i) (rep j)=1 at ij
    change A (rep j) (rep k)=1 at jk
    change A (rep k) (rep i)=1 at ki
    rw [ij,jk,ki] at z;norm_num at z
  have size : Fintype.card S≤11 := by rw [Fintype.card_coe];exact (contact_order e A tf φ base index).2
  have paid := hosts S F sy ir tris size (push lab w) (push_capacity lab hw)
  apply (hom_bound lab _ hw).trans paid
  intro i j
  have eq : A (rep (lab i)) (rep (lab j))=A i j := by
    rw [same,tf.symmetry, same,tf.symmetry]
  rcases tf.entries i j with no|yes
  · have skip : ¬F (lab i) (lab j) := by change ¬_=1;rw [eq,no];norm_num
    simp [matrixOf,skip,no]
  · have use : F (lab i) (lab j) := eq.trans yes
    simp [matrixOf,use,yes]
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.same_mask_rows
#print axioms SparseHalfSuite.Schur.small_host_from_block
