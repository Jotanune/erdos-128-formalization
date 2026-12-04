import Cayley_LeastCharacter
open Finset R3Spectral
namespace SparseHalfSuite.Regular
open Induced
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def cayley (S : Finset G) : M G := fun g h=>if g⁻¹*h∈S then 1 else 0

theorem cayley_rows (S : Finset G) (f : V G) (g : G) : row (cayley S) f g=∑ s∈S,f (g*s) := by
  classical
  have membership (h : G) : h∈neighbors S g ↔ g⁻¹*h∈S := by
    constructor
    · intro m
      obtain ⟨s,hs,rfl⟩ := mem_map.mp m
      simpa using hs
    · intro m
      exact mem_map.mpr ⟨_,m,by change g*(g⁻¹*h)=h;simp⟩
  rw [←sum_neighbors S g f]
  unfold row cayley
  simp only [←membership,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]

omit [Fintype G] in
theorem cayley_symm (S : Finset G) (inverse : ∀ s,s∈S ↔ s⁻¹∈S) : symm (cayley S) := by
  intro i j
  have iff : i⁻¹*j∈S ↔ j⁻¹*i∈S := by simpa using inverse (i⁻¹*j)
  simp only [cayley,iff]

theorem edge_test {J : Type} [Fintype J] [DecidableEq J] (A : M J) (sym : symm A)
    {i j : J} (ne : i≠j) (di : A i i=0) (dj : A j j=0) (on : A i j=1)
    {ev : ℝ} (ps : PSD (diagShift A (fun _=>ev))) : ev≤ -1 := by
  let H := diagShift A (fun _=>ev)
  have entry (u v : J) : form H (atom u) (atom v)=H u v := by simp [atom_row,row,atom,mul_ite]
  have h := ps (fun t=>1*atom i t+(-1)*atom j t)
  change 0≤form H _ _ at h
  rw [form_add_left,form_add_right,form_add_right] at h
  simp only [entry,H,diagShift,if_pos rfl,if_neg ne,if_neg ne.symm,di,dj,on,sym j i] at h
  simp only [if_true] at h;linarith

theorem cayley_four (S : Finset G) (simple : 1∉S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    (central : CentralSet S) (period : ∀ g : G,g^4=1) {ev : ℝ}
    (ps : PSD (diagShift (cayley S) (fun _=>ev)))
    (eig : ∃ f : V G,f≠0 ∧ ∀ g,row (cayley S) f g=ev*f g) :
    beta (cayley S) (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) := by
  classical
  by_cases empty : S=∅
  · subst S;obtain ⟨f,nf,e⟩ := eig
    obtain ⟨i,hi⟩ : ∃ i,f i≠0 := by by_contra! h;apply nf;funext i;exact h i
    have r := e i;rw [cayley_rows] at r;simp at r
    have z : ev=0 := r.resolve_right hi
    obtain ⟨x,_,opt,_⟩ := optimum (cayley (∅ : Finset G)) (uniform_capacity (ι:=G))
    rw [←opt,z];simp [energy,R4Rounding.cost,form,cayley_rows]
  · obtain ⟨s,edge⟩ := nonempty_iff_ne_empty.mpr empty
    have ne : (1:G)≠s := fun h=>simple (h ▸ edge)
    have diag (i : G) : cayley S i i=0 := by simp [cayley,simple]
    have neg := edge_test (cayley S) (cayley_symm S inverse) ne (diag _) (diag _)
      (show cayley S 1 s=1 by simp [cayley,edge]) ps
    exact fourth_central _ (cayley_symm S inverse) S (cayley_rows S) central inverse period (by linarith) ps eig

theorem cayley_published (S : Finset G) (simple : 1∉S) (inverse : ∀ s,s∈S ↔ s⁻¹∈S)
    (central : CentralSet S) (period : ∀ g : G,g^4=1)
    (tf : R4Sphere.TF (cayley S)) (published : R4Sphere.UnweightedSignlessBound (15/94)) {ev : ℝ}
    (ps : PSD (diagShift (cayley S) (fun _=>ev)))
    (eig : ∃ f : V G,f≠0 ∧ ∀ g,row (cayley S) f g=ev*f g) : beta (cayley S) (uniform G)≤15/752 := by
  have exactB := cayley_four S simple inverse central period ps eig
  obtain ⟨z,pos,upper⟩ := published G (cayley S) tf
  have lower := ps z;rw [shift_energy] at lower
  have deg i : row (cayley S) (fun _=>1) i=(S.card:ℝ) := by simp [cayley_rows]
  simp only [deg,←mul_sum] at upper
  apply signless_corollary (by exact_mod_cast Fintype.card_pos (α:=G)) exactB
  apply le_of_mul_le_mul_right (a:=(∑ i,(z i)^2)) _ pos
  nlinarith only [upper,lower]

end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.cayley_rows
#print axioms SparseHalfSuite.Regular.cayley_symm
#print axioms SparseHalfSuite.Regular.edge_test
#print axioms SparseHalfSuite.Regular.cayley_four
#print axioms SparseHalfSuite.Regular.cayley_published
