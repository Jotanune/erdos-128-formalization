import Paths.Counts

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical

def Profile (n k μ : ℕ) :=
  (n=5 ∧ k=2 ∧ μ=1) ∨ (n=16 ∧ k=5 ∧ μ=2) ∨ (n=100 ∧ k=22 ∧ μ=6)

theorem integer_profile {n k μ : ℕ} {t r : ℝ} (h : Band r t) (hn : (n:ℝ)=t*Paths.Bden t)
    (hk : (k:ℝ)=t*Paths.A t) (hm : (μ:ℝ)=t*(t+1)) : Profile n k μ := by
  have he : (k:ℝ) = (μ-1:ℝ)*t+2*μ := by rw [hk,hm];unfold Paths.A;ring
  have ht:=h.pos
  have hh:=h.hi
  have h₁ : 1 ≤ μ := by
    exact_mod_cast (show (1:ℝ) ≤ μ by linarith only [hm,h.floor])
  have h₂ : μ ≤ 6 := by
    exact_mod_cast (show (μ:ℝ) ≤ 6 by nlinarith only [hm,hh,mul_le_mul_of_nonneg_right hh ht.le])
  have cases : μ=1 ∨ μ=2 ∨ μ=3 ∨ μ=4 ∨ μ=5 ∨ μ=6 := by omega
  unfold Paths.Bden at hn
  rcases cases with hμ|hμ|hμ|hμ|hμ|hμ <;> subst μ <;> norm_num at hm he
  · have e : (n:ℝ)=5 := by
      linear_combination hn-(t^2+5*t+5)*hm
    exact Or.inl ⟨by exact_mod_cast e,by exact_mod_cast he,rfl⟩
  · have ht1 : t=1 := by
      apply mul_left_cancel₀ (by linarith only [ht] : t+2≠0)
      linarith only [hm]
    rw [ht1] at hn he
    norm_num at hn he
    exact Or.inr (Or.inl ⟨by exact_mod_cast hn,by exact_mod_cast he,rfl⟩)
  · have h₁' : 5/4<t := by
      by_contra! hle
      nlinarith only [hm,hle,mul_le_mul_of_nonneg_right hle ht.le]
    have h₂' : t<3/2 := by
      by_contra! hge
      nlinarith only [hm,hge,mul_le_mul_of_nonneg_right hge ht.le]
    have k₁ : 8<k := by exact_mod_cast (show 8<(k:ℝ) by linarith only [he,h₁'])
    have k₂ : k<9 := by exact_mod_cast (show (k:ℝ)<9 by linarith only [he,h₂'])
    omega
  · have h₁' : 3/2<t := by
      by_contra! hle
      nlinarith only [hm,hle,mul_le_mul_of_nonneg_right hle ht.le]
    have h₂' : t<5/3 := by
      by_contra! hge
      nlinarith only [hm,hge,mul_le_mul_of_nonneg_right hge ht.le]
    have k₁ : 12<k := by exact_mod_cast (show 12<(k:ℝ) by linarith only [he,h₁'])
    have k₂ : k<13 := by exact_mod_cast (show (k:ℝ)<13 by linarith only [he,h₂'])
    omega
  · have h₁' : 7/4<t := by
      by_contra! hle
      nlinarith only [hm,hle,mul_le_mul_of_nonneg_right hle ht.le]
    have k₁ : 17<k := by exact_mod_cast (show 17<(k:ℝ) by linarith only [he,h₁'])
    have k₂ : k<18 := by
      have h₂' : t<2 := lt_of_le_of_ne hh (by intro eq;rw [eq] at hm;norm_num at hm)
      exact_mod_cast (show (k:ℝ)<18 by linarith only [he,h₂'])
    omega
  · have ht1 : t=2 := by
      apply mul_left_cancel₀ (by linarith only [ht] : t+3≠0)
      linarith only [hm]
    rw [ht1] at hn he
    norm_num at hn he
    exact Or.inr (Or.inr ⟨by exact_mod_cast hn,by exact_mod_cast he,rfl⟩)

def Examples := BlowUp K 5 2 1 ∨ BlowUp K 16 5 2 ∨ BlowUp K 100 22 6

theorem classification {t : ℝ} (h : Extremal K t) : Examples K := by
  obtain ⟨c,hc⟩:=h.canonical
  obtain ⟨i,hi⟩:=c.nonempty
  obtain ⟨j,hj,hij,h₀⟩:=h.find_nonedge hc hi
  have hp := integer_profile h.band (h.count_exact hc) (h.degrees_exact hc hi) (h.common_exact hc hi hj hij h₀)
  have he : BlowUp K c.U.card (c.adjacent i).card (c.common i j).card := by
    refine ⟨c,rfl,?_,?_,?_⟩
    · rw [h.count_exact hc]
      exact h.size_exact hc
    · intro l hl
      exact_mod_cast ((h.degrees_exact hc hl).trans (h.degrees_exact hc hi).symm)
    · intro u hu v hv hne hz
      exact_mod_cast ((h.common_exact hc hu hv hne hz).trans (h.common_exact hc hi hj hij h₀).symm)
  rcases hp with ⟨hn,hk,hm⟩|⟨hn,hk,hm⟩|⟨hn,hk,hm⟩ <;> rw [hn,hk,hm] at he
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr he)

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.integer_profile
#print axioms L128.Paths.Plan.classification
