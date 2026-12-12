import Rigidity_MissingPairs
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem missing_form (A : M I) (a c : V I) :
    missingPairs A a c=(∑ i,a i)*(∑ j,c j)-form A a c := by
  unfold missingPairs form row
  rw [sum_mul]
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;ring

theorem rotation_half (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (u v r : V I)
    (u0 : ∀ i,0≤u i) (v0 : ∀ i,0≤v i) (r0 : ∀ i,0≤r i) (box : ∀ i,u i+v i+r i≤w i)
    (free : energy A (fun i=>u i+v i)=0) (ind : energy A r=0) (cross : form A v r=0)
    {a M : ℝ} (a1 : a<1/2) (M0 : 0<M) (pair : (∑ i,u i)+(∑ i,v i)≤a)
    (enough : 1/2≤(∑ i,u i)+(∑ i,v i)+(∑ i,r i)) (major : (∑ i,r i)≤M) :
    beta A w≤(∑ i,u i)*(1/2-(∑ i,u i)-(∑ i,v i))-((1/2-a)/M)*missingPairs A u r := by
  classical
  let U := ∑ i,u i
  let Vv := ∑ i,v i
  let R := ∑ i,r i
  let q := 1/2-U-Vv
  have qpos : 0<q := by dsimp [q,U,Vv];linarith
  have qr : q≤R := by dsimp [q,U,Vv,R];linarith
  have rp : 0<R := qpos.trans_le qr
  let k := q/R
  have k0 : 0≤k := div_nonneg qpos.le rp.le
  have k1 : k≤1 := (div_le_one rp).mpr qr
  have kR : k*R=q := div_mul_cancel₀ _ rp.ne'
  let f i := (u i+v i)+k*r i
  have hf : f∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (add_nonneg (u0 i) (v0 i)) (mul_nonneg k0 (r0 i)),?_⟩,?_⟩
    · exact (add_le_add_left (mul_le_of_le_one_left (r0 i) k1) _).trans (box i)
    · simp only [f,sum_add_distrib,←mul_sum]
      change U+Vv+k*R=1/2;rw [kR];dsimp [q];ring
  have F : form A (fun i=>u i+v i) r=form A u r := by
    have H := form_add_left A u v r 1 1
    simp only [one_mul,cross,add_zero] at H;exact H
  have bill := R4Rounding.splitCost A tf.symmetry (fun i=>u i+v i) r 1 k
  simp only [one_mul,one_pow,mul_one,free,ind,mul_zero,zero_add,add_zero,F] at bill
  have b := (beta_le (A:=A) hw hf).trans_eq bill
  have miss := missing_form A u r
  change missingPairs A u r=U*R-form A u r at miss
  have h0 : 0≤missingPairs A u r := by
    apply sum_nonneg;intro i _;apply sum_nonneg;intro j _
    apply mul_nonneg (mul_nonneg (u0 i) (r0 j))
    rcases tf.entries i j with z|o <;> simp [*]
  have low : (1/2-a)/M≤k := by
    apply (div_le_iff₀ M0).mpr
    have t := mul_le_mul_of_nonneg_left major k0
    change k*R≤k*M at t
    dsimp [q,U,Vv] at kR;linarith
  have correction := mul_le_mul_of_nonneg_right low h0
  have eq : k*form A u r=U*q-k*missingPairs A u r := by rw [miss,←kR];ring
  change beta A w≤U*q-_
  linarith only [b,correction,eq]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.missing_form
#print axioms SparseHalfSuite.Deletion.rotation_half
