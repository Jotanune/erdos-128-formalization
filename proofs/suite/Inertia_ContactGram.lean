import Inertia_ContactBits
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section
variable {J : Type}

def mask (e : Extension) (A : M J) (φ : e.vertices→J) (v : J) : ℕ := by
  classical
  exact encode _ (fun p=>decide (A (φ p) v=1))

theorem mask_spec (e : Extension) (A : M J) (φ : e.vertices→J) (v : J) (p : e.vertices) :
    (mask e A φ v).testBit p.val=true ↔ A (φ p) v=1 := by
  classical
  unfold mask
  rw [encode_bit];simp

theorem mask_gram (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J) (u v : J) :
    let R p j := A (φ p) j
    (bil e.base (mask e A φ u) (mask e A φ v):ℝ)=2*correction R (product (invReal e) R) u v := by
  rw [mask_bilinear]
  dsimp only
  push_cast
  unfold correction product
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases bit : (mask e A φ u).testBit i.val=true
  · have one := (mask_spec e A φ u i).mp bit
    simp only [bit,if_true,one,one_mul,mul_sum]
    apply sum_congr rfl;intro j _
    by_cases entry : (mask e A φ v).testBit j.val=true
    · have h := (mask_spec e A φ v j).mp entry
      simp [entry,h,invReal];ring
    · have h := (tf.entries (φ j) v).resolve_right (fun k=>entry ((mask_spec e A φ v j).mpr k))
      simp [entry,h]
  · have h := (tf.entries (φ i) u).resolve_right (fun k=>bit ((mask_spec e A φ u i).mpr k))
    simp [bit,h]

theorem mask_independent (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j) (v : J) :
    independent e.base (mask e A φ v)=true := by
  let m := mask e A φ v
  have sm : m<2^e.base.rows.length := encode_range _ _
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  let a : e.vertices := ⟨i,lt⟩
  by_cases live : m.testBit i=true
  · have av := (mask_spec e A φ v a).mp live
    have d : m &&& e.base.rows[i]! = 0 := by
      apply disjoint_mask sm
      intro j bj
      have jv := (mask_spec e A φ v j).mp bj
      have tri := tf.triangle (φ a) (φ j) v
      rw [tf.symmetry v (φ a),av,jv,base] at tri
      cases edge : e.base.rows[i]!.testBit j.val with
      | false=>rfl
      | true=>
        have one : baseReal e a j=1 := by
          change ((if e.base.rows[i]!.testBit j.val then 1 else 0 : ℤ):ℝ)=1
          rw [if_pos edge];norm_num
        rw [one] at tri;norm_num at tri
    change (!m.testBit i || (m &&& e.base.rows[i]! == 0))=true
    rw [d];simp
  · change (!m.testBit i || (m &&& e.base.rows[i]! == 0))=true
    simp [live]

theorem edge_masks_disjoint (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    {u v : J} (edge : A u v=1) : mask e A φ u &&& mask e A φ v=0 := by
  apply disjoint_mask (encode_range e.base.rows.length _)
  intro i bit
  have iu := (mask_spec e A φ u i).mp bit
  cases b : (mask e A φ v).testBit i.val with
  | false=>rfl
  | true=>
    have iv := (mask_spec e A φ v i).mp b
    have tri := tf.triangle (φ i) u v
    rw [tf.symmetry v (φ i),iu,edge,iv] at tri;norm_num at tri

end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.mask_spec
#print axioms SparseHalfSuite.Schur.mask_gram
#print axioms SparseHalfSuite.Schur.mask_independent
#print axioms SparseHalfSuite.Schur.edge_masks_disjoint
