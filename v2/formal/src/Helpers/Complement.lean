import Universal.Retention
import Bound23.Minimum

namespace L128.Helpers
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Universal Universal.Fill
variable {V Ω : Type*} [Fintype V] [Fintype Ω] {G : SimpleGraph V}
  {w X Y A B : V → ℝ} {μ : Ω → ℝ} {F : Ω → V → ℝ} {b d : ℝ}

/-- The interaction is allowed to see the same sites as both summands. -/
theorem mixture (P : V → ℝ) (hf : ∀ i,lawMean μ (fun t=>F t i)=d*X i) :
    lawMean μ (fun t=>interaction G P (F t))=d*interaction G P X := by
  simp only [interaction_eq_degree_sum,lawMean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← hf i]
  simp only [lawMean,sum_mul,mul_assoc]

/-- A single random withdrawal supplies bounds at both complementary halves.
All quadratic expressions x, y, ρ, K below count both orientations. -/
theorem complementary (ce : NoCheapHalf G w b) (hw : Normalized w)
    (hy : ∀ i,0 ≤ Y i) (hp : ∀ i,X i+Y i=w i)
    (hm : ∑ i,X i=(1+d)/2) (hd : 0 ≤ d)
    (hμ : Normalized μ) (hc : ∀ t,Subweight X (F t)) (hf : ∀ t,∑ i,F t i=d/2)
    (me : ∀ i,lawMean μ (fun t=>F t i)=d/(1+d)*X i) :
    let x := 2*energy G X
    let y := 2*energy G Y
    let ρ := 2*energy G w
    let K := (1+d)*lawMean μ (fun t=>2*energy G (F t))
    2*b*(1+d) ≤ (1-d)*x+K ∧ 2*b*(1+d) ≤ y+d*(ρ-x)+K := by
  have hh : (∑ i,X i)+(∑ i,Y i)=1 := by rw [←sum_add_distrib];simpa only [hp] using hw.2
  have q (t : Ω) : b ≤ energy G X-interaction G X (F t)+energy G (F t) := by
    have hu : PhysicalHalf w (fun i=>X i+(-1)*(F t i)) := by
      refine ⟨fun i=>?_,?_⟩
      · constructor <;> linarith only [hp i,(hc t i).1,(hc t i).2,hy i]
      · rw [sum_add_distrib,←mul_sum,hf t,hm]
        ring
    have h:=ce _ hu
    rw [energy_affine] at h
    linarith only [h]
  have r (t : Ω) : b ≤ energy G Y+interaction G Y (F t)+energy G (F t) := by
    have hu : PhysicalHalf w (fun i=>Y i+1*(F t i)) := by
      refine ⟨fun i=>?_,?_⟩
      · constructor <;> linarith only [hp i,(hc t i).1,(hc t i).2,hy i]
      · rw [sum_add_distrib,←mul_sum,hf t]
        linarith only [hh,hm]
    have h:=ce _ hu
    rw [energy_affine] at h
    linarith only [h]
  have hq:=mean_mono hμ.1 q
  have hr:=mean_mono hμ.1 r
  rw [lawMean_const hμ,lawMean_add,lawMean_sub,lawMean_const hμ,mixture _ me,
    interaction_self] at hq
  rw [lawMean_const hμ,lawMean_add,lawMean_add,lawMean_const hμ,mixture _ me,
    interaction_symm] at hr
  have he:=energy_affine G X Y 1
  simp only [one_mul,one_pow,hp] at he
  have hp' : 0 < 1+d := by linarith only [hd]
  have mp : lawMean μ (fun t=>2*energy G (F t))=2*lawMean μ (fun t=>energy G (F t)) := by
    simp only [lawMean,mul_sum]
    exact sum_congr rfl fun _ _=>by ring
  dsimp only
  rw [mp,he]
  field_simp at hq hr
  rw [le_div_iff₀ hp'] at hq hr
  constructor <;> linarith only [hq,hr]

end
end L128.Helpers
#check L128.Helpers.complementary
#print axioms L128.Helpers.complementary
