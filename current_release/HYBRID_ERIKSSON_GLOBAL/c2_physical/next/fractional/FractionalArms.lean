import TwoArms

open Finset R3Spectral
namespace HybridFractionalArms
open SparseHalfSuite
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def up (w sign : V ι) : V ι := fun i=>((1+sign i)/2)*w i
def down (w sign : V ι) : V ι := fun i=>((1-sign i)/2)*w i
def imbalance (w sign : V ι) : ℝ := ∑ i, sign i*w i

/-- Two physical half purchases from any signed quota for each vertex, including repeated-root signatures. -/
theorem quota (A : M ι) (asy : symm A) (w sign : V ι) (hw : capacities w)
    (bounds : ∀ i, |sign i|≤1) (b a k : ℝ) (bad : b≤beta A w)
    (ha : |a|≤1) (hk : |a|+|1+k|≤2) :
    0≤energy A (up w sign)+energy A (down w sign)
      +(energy A w-4*b)*|imbalance w sign|-2*b*(1+(imbalance w sign)^2)
      +(a+k*imbalance w sign)*(energy A (up w sign)-energy A (down w sign)-imbalance w sign*energy A w) := by
  have wu : w = fun i=>up w sign i+down w sign i := by
    funext i;unfold up down;ring
  have posU : ∀ i,0≤up w sign i := by
    intro i;unfold up;apply mul_nonneg _ (hw.1 i)
    have h := (abs_le.mp (bounds i)).1
    linarith
  have posD : ∀ i,0≤down w sign i := by
    intro i;unfold down;apply mul_nonneg _ (hw.1 i)
    have h := (abs_le.mp (bounds i)).2
    linarith
  have twiceU : 2*∑ i, up w sign i=1+imbalance w sign := by
    unfold imbalance
    rw [←hw.2,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _;unfold up;ring
  have twiceD : 2*∑ i, down w sign i=1-imbalance w sign := by
    unfold imbalance
    rw [←hw.2,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _;unfold down;ring
  have absS : |imbalance w sign|≤1 := by
    rw [abs_le]
    constructor
    · linarith only [twiceU,sum_nonneg (fun i (_ : i∈univ) => posU i)]
    · linarith only [twiceD,sum_nonneg (fun i (_ : i∈univ) => posD i)]
  exact HybridTwoArms.arbitrary A asy w _ _ hw wu posU posD _ _ b
    (by linarith only [twiceU]) (by linarith only [twiceD]) (HybridTwoArms.feasibleH ha hk absS) bad

end
end HybridFractionalArms
#print axioms HybridFractionalArms.quota

