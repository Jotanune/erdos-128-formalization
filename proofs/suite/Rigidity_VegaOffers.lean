import Rigidity_VegaForm
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K]

def coreHand (A : M K) (u : V K) : Prop :=
  ∃ f : V K,(∀ i,0≤f i ∧ f i≤u i) ∧ (∑ i,f i)=(∑ i,u i)/2 ∧ energy A f≤(∑ i,u i)^2/50

theorem normalized_core_hand (A : M K) (u : V K) (nn : ∀ i,0≤u i)
    (sparse : ∀ v,capacities v → beta A v≤1/50) : coreHand A u := by
  classical
  let C:=∑ i,u i
  have Cn : 0≤C := sum_nonneg (fun i _=>nn i)
  by_cases zero : C=0
  · refine ⟨0,fun i=>⟨le_rfl,nn i⟩,?_,?_⟩
    · change (∑ _ : K,(0:ℝ))=C/2;simp [zero]
    · change energy A 0≤C^2/50;simp [R4Rounding.cost,form,row,zero]
  · have cp:=lt_of_le_of_ne Cn (Ne.symm zero)
    let v i:=u i/C
    have law : capacities v := ⟨fun i=>div_nonneg (nn i) cp.le,by simp only [v,div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ zero⟩
    obtain ⟨f,box,ef,_⟩:=optimum A law
    refine ⟨fun i=>C*f i,fun i=>⟨mul_nonneg cp.le (box.1 i).1,?_⟩,?_,?_⟩
    · have h:=mul_le_mul_of_nonneg_left (box.1 i).2 cp.le
      change C*f i≤C*(u i/C) at h;field_simp [zero] at h;exact h
    · rw [←mul_sum,box.2];change C*(1/2)=C/2;ring
    · change R4Rounding.cost A (fun i=>C*f i)≤C^2/50
      rw [R4Rounding.costScale];change C^2*energy A f≤_;rw [ef]
      nlinarith only [mul_le_mul_of_nonneg_left (sparse v law) (sq_nonneg C)]

theorem core_offer (A : M K) (zone : K→Fin 3) (u : V K) (P : V (Fin 3))
    (law : capacities (profile u P P 0 0)) (pn : ∀ i,0≤P i)
    (hand : coreHand A u) {H : ℝ} (pmax : ∀ i,P i≤H) :
    let C:=∑ i,u i
    beta (matrix A zone) (profile u P P 0 0)≤C^2/50+C*H/2 := by
  intro C
  have sum:=law.2;rw [profile_mass] at sum
  obtain ⟨f,box,mass,cost⟩:=hand
  have half:=profile_half (P:=P) (Q:=P) (x:=0) (y:=0) (a:=0) (b:=0) (R:=0)
    box (fun i=>⟨pn i,le_rfl⟩) (fun i=>⟨le_rfl,pn i⟩) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩ (by
      simp only [Pi.zero_apply,sum_const_zero,add_zero];linarith only [sum,mass])
  have buy:=beta_le (A:=matrix A zone) law half
  rw [profile_energy] at buy
  simp only [Pi.zero_apply,sum_const_zero,add_zero,zero_mul,sub_self,mul_zero] at buy
  have bd:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (pmax (zone i)) (box i).1)
  rw [←sum_mul,mass] at bd
  rw [zone_integral] at buy
  dsimp only [C];linarith only [buy,cost,bd]

theorem matching_allocation {s U V : ℝ} (cap : s≤1/2) (un : 0≤U) (vn : 0≤V)
    (room : 1/2≤s+2*U+2*V) : ∃ v t : ℝ, (0≤v ∧ v≤U) ∧ (0≤t ∧ t≤V) ∧
      s+2*v+2*t=1/2 ∧ 2*v*t≤U*max 0 (1/2-s-2*U) := by
  by_cases full : (1/2-s)/2≤U
  · refine ⟨(1/2-s)/2,0,⟨by linarith only [cap],full⟩,⟨le_rfl,vn⟩,by ring,?_⟩
    rw [mul_zero];exact mul_nonneg un (le_max_left _ _)
  · refine ⟨U,(1/2-s)/2-U,⟨un,le_rfl⟩,⟨by linarith,by linarith only [room]⟩,by ring,?_⟩
    rw [max_eq_right (show 0≤1/2-s-2*U by linarith)];apply le_of_eq;ring
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.normalized_core_hand
#print axioms SparseHalfSuite.Graphon.Vega.core_offer
#print axioms SparseHalfSuite.Graphon.Vega.matching_allocation
