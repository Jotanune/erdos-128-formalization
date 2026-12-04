import Main_CubicKernel
import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts PentagonGluing
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

def QuotaBound (A : M I) (a : V I) (t M : ℝ) : Prop :=
  ∃ (Ω : Type) (fin : Fintype Ω), ∃ (π : V Ω) (g : Ω→V I),
    @CenteredQuota I Ω _ fin a t π g ∧ @average Ω fin π (fun s=>energy A (g s))≤M

theorem quota_mono {A : M I} {a : V I} {t M N : ℝ} (h : QuotaBound A a t M) (le : M≤N) : QuotaBound A a t N := by
  obtain ⟨Ω,fin,π,g,center,bill⟩ := h
  exact ⟨Ω,fin,π,g,center,bill.trans le⟩

theorem proportional_quota (A : M I) (a : V I) (law : capacities a) {t : ℝ} (lo : 0≤t) (hi : t≤1) :
    QuotaBound A a t (t^2*energy A a) := by
  classical
  let π : V Unit := fun _=>1
  let f (_ : Unit) i := t*a i
  have p : capacities π := by simp [capacities,π]
  refine ⟨Unit,inferInstance,π,f,⟨p,?_,?_⟩,?_⟩
  · intro s _;refine ⟨fun i=>⟨mul_nonneg lo (law.1 i),mul_le_of_le_one_left (law.1 i) hi⟩,?_⟩
    simp [f,←mul_sum,law.2]
  · intro i;exact avg_constant π p (t*a i)
  · have eq := avg_constant π p (energy A (f ()))
    rw [eq];exact (R4Rounding.costScale A a t).le

theorem scale_quota {A : M I} {a : V I} {t M c : ℝ} (source : QuotaBound A a t M)
    (lo : 0≤c) (hi : c≤1) : QuotaBound A a (c*t) (c^2*M) := by
  classical
  obtain ⟨Ω,fin,π,g,⟨law,box,center⟩,bill⟩ := source
  letI : Fintype Ω := fin
  let f (s : Ω) i := c*g s i
  refine ⟨Ω,fin,π,f,⟨law,?_,?_⟩,?_⟩
  · intro s sp;obtain ⟨good,mass⟩ := box s sp;refine ⟨fun i=>⟨mul_nonneg lo (good i).1,?_⟩,?_⟩
    · exact (mul_le_of_le_one_left (good i).1 hi).trans (good i).2
    · dsimp [f];rw [←mul_sum,mass]
  · intro i;dsimp [f];rw [avg_scale,center];ring
  · have eq s : energy A (f s)=c^2*energy A (g s) := R4Rounding.costScale A (g s) c
    simp_rw [eq];rw [avg_scale];exact mul_le_mul_of_nonneg_left bill (sq_nonneg c)

theorem complement_quota {A : M I} (sy : symm A) {a : V I} (cap : capacities a)
    {t M : ℝ} (source : QuotaBound A a t M) : QuotaBound A a (1-t) ((1-2*t)*energy A a+M) := by
  classical
  obtain ⟨Ω,fin,π,g,⟨law,box,center⟩,bill⟩ := source
  letI : Fintype Ω := fin
  let f (s : Ω) i := a i-g s i
  refine ⟨Ω,fin,π,f,⟨law,?_,?_⟩,?_⟩
  · intro s sp;obtain ⟨good,mass⟩ := box s sp;refine ⟨fun i=>⟨sub_nonneg.mpr (good i).2,sub_le_self _ (good i).1⟩,?_⟩
    dsimp [f];rw [sum_sub_distrib,cap.2,mass]
  · intro i;change average π ((fun _=>a i)-(fun s=>g s i))=(1-t)*a i;rw [map_sub,avg_constant π law,center];ring
  · have point s : energy A (f s)=energy A a+energy A (g s)-form A a (g s) := by
      have h := R4Rounding.splitCost A sy a (g s) 1 (-1)
      change energy A (fun i=>1*a i+(-1)*g s i)=1^2*energy A a+(-1)^2*energy A (g s)+1*(-1)*form A a (g s) at h
      simpa [f,sub_eq_add_neg] using h
    have cross : average π (fun s=>form A a (g s))=2*t*energy A a := by
      rw [right_average];simp_rw [center];unfold energy R4Rounding.cost form row
      simp only [mul_left_comm _ t,←mul_sum];ring
    simp_rw [point]
    change average π (((fun _=>energy A a)+(fun s=>energy A (g s)))-(fun s=>form A a (g s)))≤_
    rw [map_sub,map_add,avg_constant π law,cross];linarith only [bill]
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.quota_mono
#print axioms SparseHalfSuite.CubicLaw.proportional_quota
#print axioms SparseHalfSuite.CubicLaw.scale_quota
#print axioms SparseHalfSuite.CubicLaw.complement_quota
