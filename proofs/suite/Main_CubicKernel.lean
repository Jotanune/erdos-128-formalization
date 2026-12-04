import Main_ForestSquaredMoments
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def CenteredQuota (a : V I) (t : ℝ) (π : V Ω) (g : Ω→V I) : Prop :=
  capacities π ∧ (∀ s,0<π s → (∀ i,0≤g s i ∧ g s i≤a i) ∧ (∑ i,g s i)=t) ∧
  ∀ i,average π (fun s=>g s i)=t*a i

def centeredKernel (A : M I) (a : V I) (v i : I) := A v i-row A a v-row A a i+average a (row A a)

theorem kernel_means (A : M I) (sy : symm A) (a : V I) (p : capacities a) (v : I) :
    average a (centeredKernel A a v)=0 ∧ average a (fun i=>centeredKernel A a i v)=0 := by
  let d := row A a
  let k := average a d
  have term i : a i*centeredKernel A a v i=A v i*a i-d v*a i-a i*d i+k*a i := by
    dsimp [centeredKernel,d,k];ring
  have zero : average a (centeredKernel A a v)=0 := by
    change (∑ i,a i*centeredKernel A a v i)=_
    simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,p.2,mul_one]
    change d v-d v-k+k=0;ring
  refine ⟨zero,?_⟩
  have sym i : centeredKernel A a i v=centeredKernel A a v i := by unfold centeredKernel;rw [sy i v];ring
  simpa only [sym] using zero

theorem kernel_quota_law (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    {t : ℝ} (top : t≤32/125) (degrees : ∀ i,0<a i → row A a i≤t)
    (dense : 13*t/20≤average a (row A a)) :
    let θ : ℝ := 93/157
    CenteredQuota a t a (fun v i=>a i*(t+θ*centeredKernel A a v i)) := by
  intro θ
  let d := row A a
  let k := average a d
  have d0 i : 0≤d i := sum_nonneg (fun j _=>mul_nonneg (by rcases tf.entries i j with z|z <;> simp [z]) (law.1 j))
  have ktop : k≤t := average_cap a law d t degrees
  have base i (j : I) (ip : 0<a i) (jp : 0<a j) :
      0≤t+θ*centeredKernel A a i j ∧ t+θ*centeredKernel A a i j≤1 := by
    have e := tf.entries i j
    have lo : 0≤A i j := by rcases e with z|z <;> simp [z]
    have hi : A i j≤1 := by rcases e with z|z <;> simp [z]
    change 0≤t+93/157*(A i j-d i-d j+k) ∧ t+93/157*(A i j-d i-d j+k)≤1
    change 13*t/20≤k at dense
    constructor <;> linarith only [lo,hi,d0 i,d0 j,degrees i ip,degrees j jp,ktop,dense,top]
  refine ⟨law,?_,?_⟩
  · intro s sp;constructor
    · intro i
      rcases (law.1 i).eq_or_lt with z|pos
      · simp [←z,le_rfl]
      · exact ⟨mul_nonneg pos.le (base s i sp pos).1,mul_le_of_le_one_right pos.le (base s i sp pos).2⟩
    · have h := (kernel_means A tf.symmetry a law s).1
      have term i : a i*(t+θ*centeredKernel A a s i)=t*a i+θ*(a i*centeredKernel A a s i) := by ring
      simp only [term,sum_add_distrib,←mul_sum,law.2,mul_one]
      change t+θ*average a (centeredKernel A a s)=t;rw [h];ring
  · intro i
    have h := (kernel_means A tf.symmetry a law i).2
    have term s : a s*(a i*(t+θ*centeredKernel A a s i))=(t*a i)*a s+(θ*a i)*(a s*centeredKernel A a s i) := by ring
    change (∑ s,a s*(a i*(t+θ*centeredKernel A a s i)))=_
    simp only [term,sum_add_distrib,←mul_sum,law.2,mul_one]
    change t*a i+(θ*a i)*average a (fun s=>centeredKernel A a s i)=t*a i;rw [h];ring
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.kernel_means
#print axioms SparseHalfSuite.CubicLaw.kernel_quota_law
