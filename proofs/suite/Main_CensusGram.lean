import Main_SphericalHalf
import Main_PolicyTerminalPhysical
import R2_Census
open Finset R3Spectral SpectralReplay
namespace SparseHalfSuite.Census
open ReplayBounds
noncomputable section
variable {I K:Type} [Fintype I] [DecidableEq I] [Fintype K]

def gramRows (v:I→K→ℝ) (i j:I):ℝ:=∑ k,v i k*v j k

def privateGram (v:I→K→ℝ) (i j:I):ℝ:=gramRows v i j+if i=j then 1-gramRows v i i else 0

theorem private_gram_corr (v:I→K→ℝ) (bounded:∀ i,gramRows v i i≤1):privateGram v∈corr:=by
  refine ⟨?_,?_,?_⟩
  · intro i j
    by_cases h:i=j
    · subst j;rfl
    · simp [privateGram,h,Ne.symm h,gramRows,mul_comm]
  · intro i;simp [privateGram]
  · intro u
    have gramEq: (∑ i:I,∑ j:I,u i*(gramRows v i j*u j))=∑ k:K,(∑ i:I,u i*v i k)^2:=by
      let term (i j:I) (k:K):=u i*(v i k*v j k*u j)
      have expand (i j:I):u i*(gramRows v i j*u j)=∑ k,term i j k:=by
        simp only [gramRows,Finset.sum_mul,Finset.mul_sum,term]
      have swap (i:I):(∑ j:I,∑ k:K,term i j k)=∑ k:K,∑ j:I,term i j k:=sum_comm
      simp_rw [expand,swap]
      rw [sum_comm]
      apply sum_congr rfl;intro k _
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      dsimp [term];ring
    have eq: form (privateGram v) u u=(∑ k:K,(∑ i:I,u i*v i k)^2)+∑ i:I,(1-gramRows v i i)*(u i)^2:=by
      unfold form row privateGram
      simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
        mul_add,Finset.mul_sum]
      rw [gramEq];congr 1;apply sum_congr rfl;intro i _;ring
    rw [eq];exact add_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))
      (sum_nonneg (fun i _=>mul_nonneg (sub_nonneg.mpr (bounded i)) (sq_nonneg _)))

theorem census_value_le (A:M I) (w:V I) (X:M I) (h:X∈corr):R4Sphere.sphereValue A w≤gramCost A w X:=by
  obtain ⟨Y,mem,opt⟩:=minimum_exists A w
  rw [R4Sphere.valueAtMin A w mem opt];exact opt h

end
end SparseHalfSuite.Census
#print axioms SparseHalfSuite.Census.private_gram_corr
#print axioms SparseHalfSuite.Census.census_value_le
