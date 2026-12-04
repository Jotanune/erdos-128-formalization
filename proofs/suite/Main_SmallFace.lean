import Inertia_Minimum
import Rigidity_ParityModel
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.DegreeReduction
open Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem small_face {E : I→I→Prop} [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (minOrder : MinimalOrder (Fintype.card I)) {p : V I}
    (cap : capacities p) (v : I) (face : p v=0) : beta (matrixOf E) p≤1/50 := by
  classical
  let J := {i : I // i≠v}
  let phi (j : J) := j.val
  let q (j : J) := p j.val
  let F (i j : J) := E i.val j.val
  letI : DecidableRel F := Classical.decRel _
  have packed : push phi q=p := by
    funext j
    by_cases h : j=v
    · subst j
      simp [push,phi,face,show ∀ a : J,a.val≠v from fun a=>a.property]
    · have eq (a : J) : phi a=j ↔ a=⟨j,h⟩ := ⟨fun e=>Subtype.ext e,fun e=>congrArg Subtype.val e⟩
      unfold push
      rw [Finset.sum_eq_single (⟨j,h⟩ : J)]
      · simp [eq,q]
      · intro b _ ne;exact if_neg (fun e=>ne ((eq b).mp e))
      · simp
  have qc : capacities q := ⟨fun i=>cap.1 _, (push_mass phi q).symm.trans (packed ▸ cap.2)⟩
  have fewer : Fintype.card J<Fintype.card I := by
    apply Fintype.card_lt_of_injective_not_surjective phi Subtype.val_injective
    rintro all
    obtain ⟨i,iv⟩ := all v
    exact i.property iv
  have paid := minOrder J F fewer (fun _ _ h=>sy h) (fun i=>ir i.val) (fun i j k=>tf i.val j.val k.val)
    q qc
  have same (i j : J) : matrixOf F i j=matrixOf E (phi i) (phi j) := by
    by_cases edge : E i.val j.val <;> simp [matrixOf,F,phi,edge]
  have lift := ParityModel.complete_pullback phi (matrixOf E) qc
  rw [←show matrixOf F=(fun i j=>matrixOf E (phi i) (phi j)) from funext (fun i=>funext (same i)),packed] at lift
  exact lift ▸ paid

theorem light_site {A : M I} {w : V I} (hw : capacities w) (v : I) (hd : A v v=0)
    (bad : 1/50<beta A w) : w v<1/2 := by
  by_contra! h
  let f (i : I) := (1/2:ℝ)*atom v i
  have hf : f∈halves w := by
    refine ⟨fun i=>?_,by simp [f,atom,mul_ite]⟩
    by_cases eq : i=v
    · subst i;simpa [f,atom] using h
    · simp [f,atom,eq,hw.1 i]
  have zero : energy A f=0 := by simp [energy,R4Rounding.cost,form,row,f,atom,mul_ite,ite_mul,hd]
  have bound := beta_le (A:=A) hw hf
  rw [zero] at bound;linarith

theorem restore {A : M I} (sy : symm A) (nn : ∀ i j,0≤A i j) {v : I}
    (diag : A v v=0) {w r : V I} (hw : capacities w) (u : ℝ)
    (u0 : 0≤u) (uHalf : u<1/2) (r0 : ∀ i,0≤r i) (empty : r v=0)
    (limited : ∀ i,r i+u*atom v i≤w i) (sumR : ∑ i,r i=1-2*u)
    (face : ∀ p : V I,capacities p → p v=0 → beta A p≤1/50) :
    beta A w≤(1-2*u)^2/50+u*row A r v := by
  let s := 1-2*u
  have sp : 0<s := by dsimp [s];linarith
  let p (i : I) := r i/s
  have cp : capacities p := by
    refine ⟨fun i=>div_nonneg (r0 i) sp.le,?_⟩
    simp [p,div_eq_mul_inv,←sum_mul,sumR,s,sp.ne']
  have pv : p v=0 := by simp [p,empty]
  obtain ⟨f,hf,ef,_⟩ := optimum A cp
  let g (i : I) := s*f i
  have gbound i : g i≤r i := by
    have h := (le_div_iff₀ sp).mp ((hf.1 i).2 : f i≤r i/s)
    simpa [g,mul_comm] using h
  have g0 i : 0≤g i := mul_nonneg sp.le (hf.1 i).1
  have occ : (fun i=>g i+u*atom v i)∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (g0 i) (mul_nonneg u0 (by simp [atom];positivity)),
      (add_le_add_right (gbound i) _).trans (limited i)⟩,?_⟩
    simp [g,sum_add_distrib,←mul_sum,atom,hf.2,s];ring
  have bill := beta_le (A:=A) hw occ
  rw [Cuts.one_site_shift sy v diag] at bill
  have eg : energy A g=s^2*energy A f := by simpa [g] using R4Rounding.splitCost A sy f f s 0
  rw [eg,ef] at bill
  have upper := mul_le_mul_of_nonneg_left (face p cp pv) (sq_nonneg s)
  have link := mul_le_mul_of_nonneg_left (row_mono nn gbound v) u0
  dsimp [s] at bill upper
  linarith
end
end SparseHalfSuite.DegreeReduction
#print axioms SparseHalfSuite.DegreeReduction.small_face
#print axioms SparseHalfSuite.DegreeReduction.light_site
#print axioms SparseHalfSuite.DegreeReduction.restore
