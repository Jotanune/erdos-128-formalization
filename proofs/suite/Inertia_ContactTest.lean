import Inertia_ContactGram
open Finset R3Spectral
namespace SparseHalfSuite.Schur
open Contacts
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

theorem contact_test (e : Extension) (A : M J) (tf : R4Sphere.TF A) (φ : e.vertices→J)
    (base : ∀ i j,A (φ i) (φ j)=baseReal e i j)
    (index : IndexAtMost 3 (fun x=>form A x x)) :
    let m := mask e A φ
    (∀ i,m i≠0 → m i∉e.base.rows → m i∈newMasks e.base) ∧
    (∀ i j,compatible e.base (m i) (m j)=true) := by
  let m := mask e A φ
  let R (p : e.vertices) i := A (φ p) i
  let K := correction R (product (invReal e) R)
  let S (i j : J) := A i j-K i j
  have ps : PSD S := graph_contacts e A tf.symmetry φ base index
  have sk : symm K := correction_symmetric _ (fun i j=>by unfold invReal;rw [(symmetric_table e i j).2]) R
  have ss : symm S := fun i j=>congrArg₂ (·-·) (tf.symmetry i j) (sk i j)
  have gram i j : (bil e.base (m i) (m j):ℝ)=2*K i j := mask_gram e A tf φ i j
  have diag i : S i i= -K i i := by simp [S,tf.diagonal]
  have di i : 0≤S i i := by
    have d := ps (atom i)
    simpa [atom_row,row,atom,mul_ite] using d
  constructor
  · intro i ne fresh
    have zero : bil e.base (m i) (m i)≤0 := by
      have c : (bil e.base (m i) (m i):ℝ)≤0 := by linarith only [gram i i,di i,diag i]
      exact_mod_cast c
    have lim : m i<2^e.base.rows.length := encode_range _ _
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr lim,?_⟩
    change ((m i != 0) && independent e.base (m i) && !e.base.rows.contains (m i) && decide (_≤0))=true
    simp [ne,mask_independent e A tf φ base i,fresh,zero,m]
  · intro i j
    have det := psd_two_by_two ss ps i j
    rw [diag,diag] at det
    change (A i j-K i j)^2≤_ at det
    let a := bil e.base (m i) (m i)
    let b := bil e.base (m j) (m j)
    let c := bil e.base (m i) (m j)
    have aa : (a:ℝ)=2*K i i := gram i i
    have bb : (b:ℝ)=2*K j j := gram j j
    have cc : (c:ℝ)=2*K i j := gram i j
    change (decide (c*c≤a*b) || ((m i &&& m j == 0) && decide ((2-c)*(2-c)≤a*b)))=true
    rcases tf.entries i j with no|yes
    · have h : (c:ℝ)*c≤(a:ℝ)*b := by rw [aa,bb,cc];rw [no] at det;nlinarith only [det]
      have h' : c*c≤a*b := by exact_mod_cast h
      simp [h']
    · have h : (2-(c:ℝ))*(2-c)≤(a:ℝ)*b := by rw [aa,bb,cc];rw [yes] at det;nlinarith only [det]
      have h' : (2-c)*(2-c)≤a*b := by exact_mod_cast h
      have disj : m i &&& m j=0 := edge_masks_disjoint e A tf φ yes
      simp [disj,h']
end
end SparseHalfSuite.Schur
#print axioms SparseHalfSuite.Schur.contact_test
