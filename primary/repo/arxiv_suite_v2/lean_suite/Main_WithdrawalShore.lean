import Main_CenteredWithdrawal
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- A centred purchase from the prescribed nonnormalised capacity. Both
mean energy ceilings apply to the same chosen law and the same linear
marginals, so it may be used in several linear cost objectives at once. -/
theorem withdrawal_on_capacity (A : M I) (tf : R4Sphere.TF A) (V : I→ℝ) (v0 : ∀ i,0≤V i)
    {t m : ℝ} (mass : (∑ i,V i)=m) (mp : 0<m) (quota : 0≤t ∧ t≤m)
    (bisection : DiscreteParts 2 (1/16)) (trisection : DiscreteParts 3 (1/36)) :
    ∃ (Ω : Type) (fin : Fintype Ω) (π : Ω→ℝ) (g : Ω→I→ℝ),@capacities Ω fin π ∧
      (∀ s i,0≤g s i ∧ g s i≤V i) ∧ (∀ s,(∑ i,g s i)=t) ∧
      (∀ i,@average Ω fin π (fun s=>g s i)=(t/m)*V i) ∧
      @average Ω fin π (fun s=>energy A (g s))≤min (t^3/(3*m)) (((2*t-m)/m)*energy A V+(m-t)^3/(3*m)) := by
  classical
  let a i:=V i/m
  let q:=t/m
  have qp : 0≤q := div_nonneg quota.1 mp.le
  have qh : q≤1 := (div_le_one mp).mpr quota.2
  have law : capacities a := ⟨fun i=>div_nonneg (v0 i) mp.le,by simp [a,div_eq_mul_inv,←sum_mul,mass,mp.ne']⟩
  have E : energy A a=(1/m)^2*energy A V := by
    have eq : a=fun i=>(1/m)*V i := by funext i;dsimp [a];ring
    rw [eq];exact R4Rounding.costScale A V (1/m)
  obtain ⟨Ω,fin,π,h,⟨prob,box,center⟩,bill⟩:=(centered_withdrawal A tf a law bisection trisection qp qh).1
  letI : Fintype Ω:=fin
  let f s (i : I):=if 0<π s then m*h s i else q*V i
  have restore i : m*a i=V i := by dsimp [a];field_simp
  have mq : m*q=t := by dsimp [q];field_simp
  refine ⟨Ω,fin,π,f,prob,?_,?_,?_,?_⟩
  · intro s i;by_cases sp : 0<π s
    · simp only [f,if_pos sp];exact ⟨mul_nonneg mp.le ((box s sp).1 i).1,(mul_le_mul_of_nonneg_left ((box s sp).1 i).2 mp.le).trans_eq (restore i)⟩
    · simp only [f,if_neg sp];exact ⟨mul_nonneg qp (v0 i),mul_le_of_le_one_left (v0 i) qh⟩
  · intro s;by_cases sp : 0<π s
    · simp only [f,if_pos sp,←mul_sum,(box s sp).2,mq]
    · simp only [f,if_neg sp,←mul_sum,mass];exact div_mul_cancel₀ _ mp.ne'
  · intro i
    have eq s : π s*f s i=m*(π s*h s i) := by
      rcases (prob.1 s).eq_or_lt with z|p
      · simp [←z]
      · simp only [f,if_pos p];ring
    change (∑ s,π s*f s i)=_;simp only [eq,←mul_sum]
    change m*average π (fun s=>h s i)=_;rw [center,mul_left_comm,restore]
  · have eq s : π s*energy A (f s)=m^2*(π s*energy A (h s)) := by
      rcases (prob.1 s).eq_or_lt with z|p
      · simp [←z]
      · have sa : f s=(fun i=>m*h s i) := by funext i;simp [f,p]
        rw [sa,energy,R4Rounding.costScale];change π s*(m^2*energy A (h s))=_;ring
    change (∑ s,π s*energy A (f s))≤_;simp only [eq,←mul_sum]
    apply le_min
    · have h₁:=mul_le_mul_of_nonneg_left (le_trans bill (min_le_left _ _)) (sq_nonneg m)
      refine h₁.trans_eq ?_;dsimp [q];field_simp;ring
    · have h₂:=mul_le_mul_of_nonneg_left (le_trans bill (min_le_right _ _)) (sq_nonneg m)
      refine h₂.trans_eq ?_;rw [E];dsimp [q];field_simp;ring
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.withdrawal_on_capacity
