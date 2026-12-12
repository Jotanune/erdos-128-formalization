import Main_Core
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section

/-- In the Rayleigh convention the energy is half the ordered quadratic form. -/
theorem lottery {ι : Type} [Fintype ι] [DecidableEq ι] (A : M ι) (hs : symm A)
    (s t : V ι) (m : ℝ) (hm : 0 ≤ m) (hs0 : ∀ i,0≤s i) (ht0 : ∀ i,0≤t i)
    (ms : ∑ i,s i=(1+m)/2) (mt : ∑ i,t i=(1-m)/2) :
    let k := (1+m)⁻¹
    let low : V ι := fun i => k*s i
    let high : V ι := fun i => (1-k)*s i+t i
    let w : V ι := fun i => s i+t i
    low ∈ halves w ∧ high ∈ halves w ∧
    (1-k/2)*energy A low+(k/2)*energy A high =
      (energy A s + energy A t + m*energy A w)/(2*(1+m)^2) ∧
    beta A w ≤ (energy A s + energy A t + m*energy A w)/(2*(1+m)^2) := by
  classical
  dsimp only
  let k := (1+m)⁻¹
  have den : 0 < 1+m := by linarith
  have k0 : 0 ≤ k := inv_nonneg.mpr den.le
  have k1 : k ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ik : k*(1+m)=1 := inv_mul_cancel₀ den.ne'
  have low : (fun i => k*s i) ∈ halves (fun i => s i+t i) := by
    refine ⟨fun i => ⟨mul_nonneg k0 (hs0 i),?_⟩,?_⟩
    · linarith [mul_le_of_le_one_left (hs0 i) k1,ht0 i]
    · rw [← Finset.mul_sum,ms];linarith only [ik]
  have high : (fun i => (1-k)*s i+t i) ∈ halves (fun i => s i+t i) := by
    refine ⟨fun i => ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr k1) (hs0 i)) (ht0 i),?_⟩,?_⟩
    · linarith [mul_nonneg k0 (hs0 i)]
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,ms,mt];linarith only [ik]
  have w : capacities (fun i => s i+t i) := ⟨fun i => add_nonneg (hs0 i) (ht0 i),
    by rw [Finset.sum_add_distrib,ms,mt];ring⟩
  have e0 := R4Rounding.splitCost A hs s t k 0
  have e1 := R4Rounding.splitCost A hs s t (1-k) 1
  have ew := R4Rounding.splitCost A hs s t 1 1
  simp only [one_mul,one_pow,mul_one,zero_mul,add_zero,zero_pow (by decide : 2≠0),mul_zero] at e0 e1 ew
  refine ⟨low,high,?_,?_⟩
  · change (1-k/2)*_ + (k/2)*_ = _
    unfold energy
    rw [e0,e1,ew]
    dsimp [k]; field_simp; ring
  · obtain ⟨f,hf,hb,hpay⟩ := R4Rounding.physicalCut A hs s t m hs0 ht0 hm ms mt
    apply (beta_le w ⟨hb,hf⟩).trans
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hpay]

theorem cut_factor (x : ℝ) :
    3/125-x*(1/25+x*(1/2-x)/2)=(x-2/5)^2*(x/2+3/20) := by ring

theorem domain {x j : ℝ} (cutCap : j≤2/47)
    (big : 23/50 ≤ x → j ≤ 2/47+x*(1/2-x)/2-49/2000)
    (pay : 4*(49/2000)*(1-x)^2≤j) : 1/3 < x ∧ x < 23/50 := by
  constructor
  · by_contra! h
    nlinarith only [cutCap,pay,h,sq_nonneg (x-1/3)]
  · by_contra! h
    have q := big h
    nlinarith only [q,pay,h,sq_nonneg (x-23/50)]

theorem structural_degree {b u d γ : ℝ} (hu : 0<u) (eq : b=1/50+γ)
    (remove : b≤(1-2*u)^2/50+u*(d-u)) :
    2/25+(23/25)*u+γ/u≤d := by
  have go : γ/u ≤ d-2/25-(23/25)*u := (div_le_iff₀ hu).mpr (by nlinarith)
  linarith

theorem complement_quota {x a b θ t : ℝ} (sum : x+a+b=1)
    (mass : t=1/2-x-θ*a) :
    x+θ*a+t=1/2 ∧ (1-θ)*a+b-t=1/2 := by constructor <;> linarith

theorem second_cut_minus (θ k p q cross : ℝ) :
    (1-θ)^2*p+(1-k)^2*q+(1-θ)*(1-k)*cross =
    ((1-θ)^2*p+(1-θ)*cross+q)+k*(-(1-θ)*cross-2*q)+k^2*q := by ring

theorem pentagon_pointwise {a b c d e : ℝ}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1)
    (edges : a*b+b*c+c*d+d*e+e*a=0) : a+b+c+d+e≤2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num at *

theorem pentagon_average {ι : Type} [Fintype ι] (w a b c d e : V ι) (hw : capacities w)
    (ind : ∀ i, a i+b i+c i+d i+e i≤2) :
    (∑ i,w i*a i)+(∑ i,w i*b i)+(∑ i,w i*c i)+(∑ i,w i*d i)+(∑ i,w i*e i)≤2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (ind i) (hw.1 i))
  simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul] using h

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.lottery
#print axioms SparseHalfSuite.Cuts.cut_factor
#print axioms SparseHalfSuite.Cuts.domain
#print axioms SparseHalfSuite.Cuts.structural_degree
#print axioms SparseHalfSuite.Cuts.complement_quota
#print axioms SparseHalfSuite.Cuts.second_cut_minus
#print axioms SparseHalfSuite.Cuts.pentagon_pointwise
#print axioms SparseHalfSuite.Cuts.pentagon_average
