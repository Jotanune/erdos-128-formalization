import Rigidity_Fibers
import Rigidity_RotationMean
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem five_cycle_mass (t : Fin 5→ℝ) (i : Fin 5) :
    t i+t (i+1)+t (i+2)+t (i+3)+t (i+4)=∑ j,t j := by
  let e : Fin 5≃Fin 5 := ⟨fun j=>i+j,fun j=>j-i,fun j=>by dsimp;omega,fun j=>by dsimp;omega⟩
  have eq := Equiv.sum_comp e t
  change (∑ j : Fin 5,t (i+j))=∑ j,t j at eq
  conv_lhs at eq => simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
  change t i+(t (i+1)+(t (i+2)+(t (i+3)+t (i+4))))=∑ j,t j at eq
  linarith

theorem single_rotation (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4) (p j q : Fin 5)
    (pj : p≠j) (jq : j≠q) (pq : p≠q) (pn : j≠p+1 ∧ j≠p+4) (qn : q≠j+1 ∧ q≠j+4)
    {M : ℝ} (pos : 0<M) :
    let a := fiber w s c
    let t k := ∑ v,a k v
    t p+t j≤379/1000 → 1/2≤t p+t j+t q → t q≤M →
    beta (matrixOf E) w≤t p*(1/2-t p-t j)-((1/2-379/1000)/M)*missingPairs (matrixOf E) (a p) (a q) := by
  classical
  let a := fiber w s c
  let A := matrixOf E
  let mtf := matrix_triangle E sy ir tf
  dsimp only
  intro small enough major
  have a0 k v : 0≤a k v := by dsimp [a,fiber];split <;> simp [hw.1 v]
  have sub v : a p v+a j v+a q v≤w v := by
    by_cases h : v∈s <;> by_cases hp : c v=p <;> by_cases hj : c v=j <;> by_cases hq : c v=q
    all_goals first | exact False.elim (pj (hp.symm.trans hj)) | exact False.elim (jq (hj.symm.trans hq)) |
      exact False.elim (pq (hp.symm.trans hq)) | simp [a,fiber,h,hp,hj,hq,pj,jq,pq,pj.symm,jq.symm,pq.symm,hw.1 v]
  obtain ⟨ind,same⟩ := two_fibers E w s c edges p j pj pn
  have free := independent_energy E w _ ind
  rw [same] at free
  have cost : energy A (a q)=0 := by
    exact div_eq_zero_iff.mpr (Or.inl (fiber_nonedges E w s c edges q q (by constructor <;> omega)))
  exact rotation_half (a:=379/1000) A mtf hw (a p) (a j) (a q) (a0 _) (a0 _) (a0 _) sub free cost
    (fiber_nonedges E w s c edges j q qn) (by norm_num) pos small enough major

theorem deletion_radius (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I}
    (hw : capacities w) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4)
    (remove : (∑ i,shore w sᶜ i)≤2/25) : beta (matrixOf E) w<23/1000 := by
  classical
  by_contra! bad
  let a := fiber w s c
  let A := matrixOf E
  let t (j : Fin 5) := ∑ i,a j i
  let g := value w s
  have mass : ∑ j,t j=g := fiber_total w s c rfl
  have part i : shore w s i+shore w sᶜ i=w i := by by_cases h : i∈s <;> simp [shore,h]
  have wh := sum_congr (s₁:=univ) rfl (fun i _=>part i)
  rw [sum_add_distrib,hw.2] at wh
  have side : (∑ i,shore w s i)=g := by simp [shore,g,value,sum_ite_mem]
  have g0 : 23/25≤g := by linarith only [wh,remove,side]
  obtain ⟨k,_,maxim⟩ := exists_max_image (univ : Finset (Fin 5)) t univ_nonempty
  have maxT j := maxim j (mem_univ _)
  have maxMass := sum_le_sum (s:=univ) (fun j _=>maxT j)
  simp only [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at maxMass
  norm_num at maxMass
  have pos : 0<t k := by linarith only [g0,maxMass]
  have pair p q (d : p≠q) (non : q≠p+1 ∧ q≠p+4) : t p+t q≤379/1000 :=
    pair_mass_bound E sy ir tf input hw bad s c edges p q d non
  have triple i : g-379/1000≤t i+t (i+3)+t (i+1) := by
    have comp := pair (i+2) (i+4) (by omega) (by constructor <;> omega)
    have total := five_cycle_mass t i;rw [mass] at total;linarith
  let H i := missingPairs A (a i) (a (i+1))
  have bills i : beta A w≤forward t i-((1/2-379/1000)/t k)*H i ∧
      beta A w≤backward t i-((1/2-379/1000)/t k)*H i := by
    have useP := single_rotation E sy ir tf hw s c edges i (i+3) (i+1) (by omega) (by omega) (by omega)
      (by constructor <;> omega) (by constructor <;> omega) pos
    have useQ := single_rotation E sy ir tf hw s c edges (i+1) (i+3) i (by omega) (by omega) (by omega)
      (by constructor <;> omega) (by constructor <;> omega) pos
    have eq : missingPairs A (a (i+1)) (a i)=H i := by
      unfold H;rw [missing_form,missing_form,form_symm (matrix_triangle E sy ir tf).symmetry];ring
    constructor
    · exact useP (pair _ _ (by omega) (by constructor <;> omega)) (by change 1/2≤t i+t (i+3)+t (i+1);linarith [triple i]) (maxT _)
    · have h := useQ (pair _ _ (by omega) (by constructor <;> omega)) (by change 1/2≤t (i+1)+t (i+3)+t i;linarith [triple i]) (maxT _)
      change beta A w≤backward t i-_*missingPairs A (a (i+1)) (a i) at h
      rw [eq] at h;exact h
  have holes := rotations_charge t H k mass g0 (le_refl _) maxT triple bad bills
  have paid := repair_with_holes E sy ir tf input hw s c edges remove holes.le
  exact (not_lt_of_ge bad) paid
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.five_cycle_mass
#print axioms SparseHalfSuite.Deletion.single_rotation
#print axioms SparseHalfSuite.Deletion.deletion_radius
