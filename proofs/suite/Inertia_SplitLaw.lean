import Main_MarkedCost
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section

def Centered {I Ω : Type} [Fintype I] [Fintype Ω] (A : M I) (w : V I) (π : V Ω) (f : Ω→V I) :=
  (∀ a,f a∈halves w) ∧ (∀ i,average π (fun a=>f a i)=w i/2) ∧
  average π (fun a=>energy A (f a))≤1/50

variable {I J Ω Λ : Type} [Fintype I] [Fintype J] [Fintype Ω] [Fintype Λ]
variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in theorem embed_law {K : Type} [Fintype K] [DecidableEq K] (φ : I→K) (A : M K)
    (w : V I) (π : V Ω) (f : Ω→V I)
    (law : Centered (fun i j=>A (φ i) (φ j)) w π f) :
    Centered A (push φ w) π (fun a=>push φ (f a)) := by
  obtain ⟨half,center,cost⟩ := law
  refine ⟨fun a=>⟨fun k=>⟨?_,?_⟩,(push_mass φ _).trans (half a).2⟩,?_,?_⟩
  · apply sum_nonneg;intro i _;split_ifs <;> first | exact ((half a).1 i).1 | exact le_rfl
  · apply sum_le_sum;intro i _;split_ifs <;> first | exact ((half a).1 i).2 | exact le_rfl
  · intro k;unfold push;rw [avg_sum]
    have cell i : average π (fun a=>if φ i=k then f a i else 0)=(if φ i=k then w i else 0)/2 := by
      by_cases h : φ i=k
      · simpa only [h,if_true] using center i
      · simp only [h,if_false,zero_div];change average π 0=0;exact map_zero _
    simp_rw [cell];simp only [div_eq_mul_inv,←sum_mul]
  · simp_rw [push_energy];exact cost

theorem independent_sides (A : M (I⊕J)) (sy : symm A)
    (u : V I) (v : V J) (π : V Ω) (ν : V Λ) (pu : capacities u) (pv : capacities v)
    (pr : capacities π) (law : capacities ν) (f : Ω→V I) (g : Λ→V J)
    (l : Centered (fun i j=>A (.inl i) (.inl j)) u π f)
    (r : Centered (fun i j=>A (.inr i) (.inr j)) v ν g)
    (price : (∑ i,∑ j,u i*A (.inl i) (.inr j)*v j)≤4/25)
    {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b) (total : a+b=1) :
    let w := mixedMass a b u v
    ∃ h : Ω×Λ→V (I⊕J),Centered A w (productLaw π ν) h ∧ beta A w≤1/50 := by
  let L : I→I⊕J := Sum.inl
  let R : J→I⊕J := Sum.inr
  have lu := embed_law L A u π f l
  have rv := embed_law R A v ν g r
  have left (i : I) : push L u (.inl i)=u i := by simp [L,push]
  have right (j : J) : push R v (.inr j)=v j := by simp [R,push]
  have noL (j : J) : push L u (.inr j)=0 := by simp [L,push]
  have noR (i : I) : push R v (.inl i)=0 := by simp [R,push]
  have interface : form A (push L u) (push R v)≤4/25 := by
    unfold form row;rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type,left,right,noL,noR];simp only [mul_zero,sum_const_zero,zero_mul,zero_add,add_zero]
    simpa only [mul_sum,mul_assoc] using price
  have result := centered_join A sy _ _ π ν (push_capacity L pu) (push_capacity R pv) pr law
    _ _ lu.1 rv.1 lu.2.1 rv.2.1 lu.2.2 rv.2.2 interface a0 b0 total
  have eq : (fun i=>a*push L u i+b*push R v i)=mixedMass a b u v := by
    funext i;cases i <;> simp [mixedMass,left,right,noL,noR]
  rw [eq] at result
  exact ⟨_,⟨result.1,result.2.1,result.2.2.1⟩,result.2.2.2⟩
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.embed_law
#print axioms SparseHalfSuite.PentagonGluing.independent_sides

