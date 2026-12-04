import Inertia_MinimumMixture
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I C : Type} [Fintype I] [Nonempty I] [Fintype C]

theorem tangent_alternative (l : C→V I)
    (test : ∀ v : V I,(∑ i,v i)=0 → ∃ c,0≤∑ i,v i*l c i) :
    ∃ (p : V C) (k : ℝ),capacities p ∧ ∀ i,mixture l p i=k := by
  obtain ⟨c₀,_⟩:=test (fun _=>0) (by simp)
  haveI : Nonempty C:=⟨c₀⟩
  let μ (c : C):=(∑ i,l c i)/(Fintype.card I : ℝ)
  let g (c : C) (i : I):=l c i-μ c
  have npos : (0:ℝ)<Fintype.card I:=by exact_mod_cast Fintype.card_pos
  have centered c : (∑ i,g c i)=0 := by
    simp [g,μ,sum_sub_distrib];field_simp
  obtain ⟨p,hp,projection⟩:=finite_mixture_projection g
  let m:=mixture g p
  have tangent : (∑ i,m i)=0:=by
    change (∑ i,∑ c,p c*g c i)=0
    rw [sum_comm];simp_rw [←mul_sum,centered,mul_zero,sum_const_zero]
  obtain ⟨c,choice⟩:=test (fun i=> -m i) (by rw [sum_neg_distrib,tangent,neg_zero])
  have crossed : (∑ i,m i*g c i)=(∑ i,m i*l c i):=by simp [g,mul_sub,sum_sub_distrib,←sum_mul,tangent]
  have proj:=projection c
  change (∑ i,m i^2)≤∑ i,m i*g c i at proj
  rw [crossed] at proj
  simp only [neg_mul,sum_neg_distrib] at choice
  have zero i : m i=0:=by
    have single:=single_le_sum (f:=fun i=>m i^2) (fun i _=>sq_nonneg (m i)) (mem_univ i)
    nlinarith only [single,choice,proj,sq_nonneg (m i)]
  refine ⟨p,∑ c,p c*μ c,hp,?_⟩
  intro i
  have vanish:=zero i
  change (∑ c,p c*(l c i-μ c))=0 at vanish
  simp only [mul_sub,sum_sub_distrib] at vanish
  exact sub_eq_zero.mp vanish

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.tangent_alternative
