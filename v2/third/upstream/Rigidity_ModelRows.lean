import Rigidity_HighSites
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

def slice (c : I→Fin 5) (w : V I) (k : Fin 5) (v : I) := if c v=k then w v else 0
def absent (A : M I) (c : I→Fin 5) (i j : I) := if linked (c i) (c j) then 1-A i j else 0
def added (A : M I) (c : I→Fin 5) (i j : I) := if linked (c i) (c j) then 0 else A i j

theorem linked_symm (k l : Fin 5) : linked k l ↔ linked l k := by unfold linked;omega

omit [Fintype I] in
theorem defect_properties (A : M I) (tf : R4Sphere.TF A) (c : I→Fin 5) :
    symm (absent A c) ∧ symm (added A c) ∧ (∀ i j,0≤absent A c i j) ∧
    (∀ i j,0≤added A c i j ∧ added A c i j≤A i j) := by
  have move i j := linked_symm (c i) (c j)
  refine ⟨fun i j=>by simp only [absent,move i j,tf.symmetry i j],
    fun i j=>by simp only [added,move i j,tf.symmetry i j],?_,?_⟩
  · intro i j;by_cases link : linked (c i) (c j) <;> rcases tf.entries i j with h|h <;> norm_num [absent,link,h]
  · intro i j;by_cases link : linked (c i) (c j) <;> rcases tf.entries i j with h|h <;> norm_num [added,link,h]

theorem defect_rows (A : M I) (c : I→Fin 5) (w : V I) (i : I) :
    let a := slice c w
    let s (k : Fin 5) := ∑ v,a k v
    let x (k : Fin 5) := row A (a k) i
    row (absent A c) w i=labelPrice s (c i)-labelPrice x (c i) ∧
    row (added A c) w i=(∑ k,x k)-labelPrice x (c i) := by
  let k := c i
  have nd : k+1≠k+4 := by omega
  have term v :
      absent A c i v*w v=(slice c w (k+4) v+slice c w (k+1) v)-
        (A i v*slice c w (k+4) v+A i v*slice c w (k+1) v) ∧
      added A c i v*w v=A i v*w v-(A i v*slice c w (k+4) v+A i v*slice c w (k+1) v) := by
    change ((if c v=k+1 ∨ c v=k+4 then 1-A i v else 0)*w v=_) ∧
      ((if c v=k+1 ∨ c v=k+4 then 0 else A i v)*w v=_)
    by_cases h : c v=k+1 <;> by_cases q : c v=k+4
    all_goals first | exact False.elim (nd (h.symm.trans q)) | simp [slice,h,q] <;> ring
  have totals : (∑ j,row A (slice c w j) i)=row A w i := by
    unfold row;rw [sum_comm]
    apply sum_congr rfl;intro v _;simp [slice,mul_ite]
  dsimp only;rw [totals]
  constructor
  · have eq := sum_congr (s₁:=univ) rfl (fun v _=>(term v).1)
    simpa only [k,labelPrice,row,sum_sub_distrib,sum_add_distrib] using eq
  · have eq := sum_congr (s₁:=univ) rfl (fun v _=>(term v).2)
    simpa only [k,labelPrice,row,sum_sub_distrib,sum_add_distrib] using eq

theorem core_holes (A : M I) (sy : symm A) (c : I→Fin 5) (w : V I) :
    energy (absent A c) w=missingCycle A (slice c w) := by
  let K := absent A c
  let a := slice c w
  have classify (i j : I) :
      (∑ k,a k i*a (k+1) j)+(∑ k,a k j*a (k+1) i)=
        (if linked (c i) (c j) then w i*w j else 0) := by
    have fst (v t : I) : (∑ k,a k v*a (k+1) t)=if c t=c v+1 then w v*w t else 0 := by
      rw [sum_eq_single (c v)]
      · simp [a,slice,mul_ite]
      · intro j _ nd;simp [a,slice,Ne.symm nd]
      · simp
    rw [fst,fst]
    have link : linked (c i) (c j) ↔ c j=c i+1 ∨ c i=c j+1 := by unfold linked;omega
    simp only [link]
    split_ifs <;> first | omega | ring
  let g (i j : I) := ∑ k,a k i*a (k+1) j*(1-A i j)
  have pair i j : g i j+g j i = w i*(K i j*w j) := by
    dsimp [g];rw [sy j i,←sum_mul,←sum_mul,←add_mul,classify]
    by_cases h : linked (c i) (c j)
    · simp [K,absent,h];ring
    · simp [K,absent,h]
  have total : (∑ i,∑ j,g i j)=missingCycle A a := by
    unfold missingCycle missingPairs
    dsimp [g];rw [sum_comm]
    conv_lhs => arg 2;ext j;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl;intro k _;rw [sum_comm]
  have e := sum_congr (s₁:=univ) rfl (fun i _=>sum_congr (s₁:=univ) rfl (fun j _=>pair i j))
  simp only [sum_add_distrib,←mul_sum] at e
  have swap : (∑ i,∑ j,g j i)=∑ i,∑ j,g i j := sum_comm
  change (∑ i,w i*(∑ j,K i j*w j))/2=missingCycle A a
  linarith only [e,swap,total]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.linked_symm
#print axioms SparseHalfSuite.Deletion.defect_properties
#print axioms SparseHalfSuite.Deletion.defect_rows
#print axioms SparseHalfSuite.Deletion.core_holes
