import Main_CubicTransform
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem reinsert (A : M I) (a B v : V I) {q m c : ℝ} (qp : 0<q) (mp : 0<m)
    (pm : q+m=1) (b0 : ∀ i,0≤B i) (v0 : ∀ i,0≤v i)
    (restore : ∀ i,B i+m*v i=a i) (mass : (∑ i,B i)=q) (free : energy A B=0)
    (res : QuotaBound A v (q/m) (c*(q/m)^3)) : QuotaBound A a q (c*q^3) := by
  classical
  obtain ⟨Ω,fin,π,g,⟨law,box,center⟩,bill⟩ := res
  letI : Fintype Ω := fin
  let P : V (Unit⊕Ω) := Sum.elim (fun _=>q) (fun s=>m*π s)
  let F : Unit⊕Ω→V I := Sum.elim (fun _=>B) (fun s i=>m*g s i)
  have fmass : capacities P := by
    refine ⟨?_,?_⟩
    · intro s;cases s with
      | inl => exact qp.le
      | inr s => exact mul_nonneg mp.le (law.1 s)
    · rw [Fintype.sum_sum_type];simpa [P,←mul_sum,law.2] using pm
  have mq : m*(q/m)=q := by field_simp
  refine ⟨Unit⊕Ω,inferInstance,P,F,⟨fmass,?_,?_⟩,?_⟩
  · intro s h;cases s with
    | inl =>
      exact ⟨fun i=>⟨b0 i,by change B i≤a i;linarith only [restore i,mul_nonneg mp.le (v0 i)]⟩,mass⟩
    | inr s =>
      have good := box s ((mul_pos_iff_of_pos_left mp).mp h)
      refine ⟨fun i=>⟨mul_nonneg mp.le (good.1 i).1,?_⟩,?_⟩
      · change m*g s i≤a i;linarith only [restore i,b0 i,mul_le_mul_of_nonneg_left (good.1 i).2 mp.le]
      · change (∑ i,m*g s i)=q;rw [←mul_sum,good.2,mq]
  · intro i
    change (∑ s,P s*F s i)=q*a i
    rw [Fintype.sum_sum_type]
    have term s : P (Sum.inr s)*F (Sum.inr s) i=m^2*(π s*g s i) := by dsimp [P,F];ring
    simp only [term,←mul_sum,Fintype.sum_unique, P, F, Sum.elim_inl]
    change q*B i+m^2*average π (fun s=>g s i)=q*a i
    rw [center,←restore];field_simp;ring
  · change (∑ s,P s*energy A (F s))≤c*q^3
    rw [Fintype.sum_sum_type]
    have term s : P (Sum.inr s)*energy A (F (Sum.inr s))=m^3*(π s*energy A (g s)) := by
      change m*π s*energy A (fun i=>m*g s i)=_
      rw [energy,R4Rounding.costScale];change m*π s*(m^2*energy A (g s))=_;ring
    simp only [term,←mul_sum,Fintype.sum_unique,P,F,Sum.elim_inl,free,mul_zero,zero_add]
    change m^3*average π (fun s=>energy A (g s))≤_
    calc _ ≤ m^3*(c*(q/m)^3) := mul_le_mul_of_nonneg_left bill (pow_nonneg mp.le 3)
         _ = c*q^3 := by field_simp
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.reinsert
