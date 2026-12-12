import Tariff.Choice

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

def reward (A : V → V → ℝ) (Q : V → ℝ) (d k : ℝ) :=
  lawMean (short Q A k) (gain A Q d)-variance A Q d

def term (A : V → V → ℝ) (Q : V → ℝ) (d k : ℝ) (i : V) :=
  lim A Q k i * gain A Q d i - gain A Q d i
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h

omit h in
theorem short_iff (i : V) :
    0 < short Q A k i ↔ 0 < Q i ∧ D A Q i < k := by
  by_cases hlt:D A Q i<k <;> simp [short,times,lim,hlt]

theorem short_sub : Subweight Q (short Q A k) := by
  intro i
  by_cases hlt:D A Q i<k <;> simp [short,times,lim,hlt,h.qp]

theorem pos_mass : 0 < mass (short Q A k) := by
  by_contra! hle
  have pos : 0<mass Q := by rw [h.mc];linarith only [h.k0]
  have z := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=short Q A k)
    (fun j _=>(h.short_sub j).1)).mp (le_antisymm hle (mass_nn fun i=>(h.short_sub i).1))
  have neg : ∀ i,0 < Q i → gain A Q d i<0 := by
    intro i hi
    apply (h.selective i _).1
    exact le_of_not_gt fun hlt=>((short_iff _).mpr ⟨hi,hlt⟩).ne (z i (mem_univ i)).symm
  have ex : ∃ i, 0<Q i := by
    by_contra! hab
    exact pos.not_ge (sum_nonpos fun i _=>hab i)
  obtain ⟨j,hj⟩:=ex
  have hn : lawMean Q (gain A Q d) < 0 := by
    unfold lawMean
    refine sum_neg' (fun i _=>?_) ⟨j,mem_univ _,mul_neg_of_pos_of_neg hj (neg _ hj)⟩
    rcases (h.qp i).eq_or_lt with he|he
    · rw [←he,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (neg _ he).le
  rw [h.mean_gain] at hn
  exact hn.not_ge (positive h.qp (f:=fun i=>delta A Q d i ^ 2) (fun _ _=>sq_nonneg _))

theorem equiv_reward : lawMean Q (term A Q d k)=reward A Q d k := by
  unfold term reward short
  rw [lawMean_sub,shift,h.mean_gain]

theorem term_nn (i : V) : 0 ≤ term A Q d k i := by
  unfold term lim
  split
  · simp
  rename_i hhi
  simpa only [zero_mul,zero_sub,neg_nonneg] using
    (h.selective i (not_lt.mp hhi)).1.le

theorem reward_nn : 0 ≤ reward A Q d k := by
  rw [←h.equiv_reward]
  exact positive h.qp fun i _=>h.term_nn i

theorem upper (i : V) :
    (D A Q i-k)*N A Q (Splus A Q d) i ≤ k * term A Q d k i := by
  by_cases hl : D A Q i<k
  · have hn : 0≤N A Q (Splus A Q d) i :=
      positive (fun j=>(row_sub h.sc h.qp i j).1) (fun j _=>le_max_right _ _)
    simp only [term,lim,if_pos hl,one_mul,sub_self,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) hn
  simp only [term,lim,if_neg hl,zero_mul,zero_sub,mul_neg]
  simpa only [neg_mul] using (h.selective i (not_lt.mp hl)).2

theorem lower (i : V) (hi : 0<Q i) :
    (d-k)*d*Splus A Q d i - d*k/x*term A Q d k i ≤
      Splus A Q d i * N A Q (fun j=>D A Q j-k) i := by
  have hm:0≤d*k/x := div_nonneg (mul_nonneg h.dp.le h.k0.le) h.x0.le
  by_cases he : D A Q i≤d
  · have hz : Splus A Q d i=0 := max_eq_right (sub_nonpos.mpr he)
    rw [hz,zero_mul,mul_zero]
    exact sub_le_self _ (mul_nonneg hm (h.term_nn _))
  have hhi := h.gap.trans (not_le.mp he)
  have heq : N A Q (fun j=>D A Q j-k) i = gain A Q d i+(d-k)*D A Q i := by
    unfold gain N delta
    rw [lawMean_sub,lawMean_sub,mean_const,mean_const,row_mass]
    ring
  have hv : Splus A Q d i = delta A Q d i := max_eq_left (sub_nonneg.mpr (le_of_not_ge he))
  have hz:= (h.selective i hhi.le).1
  rw [heq,hv,term,lim,if_neg hhi.not_gt,zero_mul]
  have hld := mul_le_mul_of_nonpos_right (h.cap i hi) hz.le
  have hp := mul_le_mul_of_nonneg_left (le_of_not_ge he)
    (mul_nonneg (sub_nonneg.mpr h.gap.le) (show 0 ≤ delta A Q d i from sub_nonneg.mpr (le_of_not_ge he)))
  linarith only [hld,hp]

theorem priced :
    (d-k)*d * lawMean Q (Splus A Q d) ≤ (k+d*k/x)*reward A Q d k := by
  have u:=mono h.qp (fun i _=>h.upper i)
  have l:=mono h.qp (fun i hi=>h.lower i hi)
  rw [swap h.sc Q (fun i=>D A Q i-k) (Splus A Q d),lawMean_smul,h.equiv_reward] at u
  rw [lawMean_sub,lawMean_smul,lawMean_smul,h.equiv_reward] at l
  linarith only [u,l]
end Touch

end
end L128.Tariff
#check L128.Tariff.Touch.pos_mass
#print axioms L128.Tariff.Touch.pos_mass
#check L128.Tariff.Touch.priced
#print axioms L128.Tariff.Touch.priced
