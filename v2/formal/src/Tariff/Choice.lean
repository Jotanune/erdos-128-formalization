import Tariff.Touch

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

/-- The selected part may depend on the excess values as well as on the row. -/
theorem priority {k : ℝ} (f : V → ℝ) (hn : ∀ i,0 ≤ P i)
    (hk : 0 < k) (hm : k≤mass P)
    (take : ∀ F,Subweight P F → mass F=k → lawMean F f<0) :
    lawMean P f < 0 ∧
    (mass P-k)*lawMean P (fun j=>max (f j) 0) ≤ -k*lawMean P f := by
  have ht:=proportional (F:=P) (Q:=P) (fun j=>⟨hn _,le_rfl⟩) hk.le (hk.trans_le hm) hm
  have hu:=take _ ht.1 ht.2
  rw [mean_scale] at hu
  have hz : lawMean P f<0 := neg_of_mul_neg_right hu (div_nonneg hk.le (hk.trans_le hm).le)
  refine ⟨hz,?_⟩
  let R : V → ℝ := fun i=>if 0<f i then P i else 0
  have hR : Subweight P R := by
    intro i
    unfold R
    split <;> simp [hn]
  have hc : lawMean P (fun j=>max (f j) 0)=lawMean R f := by
    refine sum_congr rfl fun j _=>?_
    by_cases hj:0<f j
    · simp [R,hj,max_eq_left hj.le]
    simp [R,hj,max_eq_right (not_lt.mp hj)]
  have he : 0 ≤ lawMean R f := by
    rw [←hc]
    exact positive hn (fun i _=>le_max_right _ _)
  have shortR : mass R < k := by
    by_contra! h
    obtain ⟨hs,hm'⟩ := proportional hR hk.le (hk.trans_le h) h
    have hu' := take _ hs hm'
    rw [mean_scale] at hu'
    exact hu'.not_ge (mul_nonneg (div_nonneg hk.le (hk.trans_le h).le) he)
  let a:=(k-mass R)/(mass P-mass R)
  have hgap := sub_pos.mpr (shortR.trans_le hm)
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr shortR.le) hgap.le
  have hb : a≤1 := (div_le_one hgap).mpr (sub_le_sub_right hm _)
  let F:=fun j=>R j+a*(P j-R j)
  have hf : Subweight P F := by
    intro i
    have hlt : 0≤P i-R i := sub_nonneg.mpr (hR i).2
    exact ⟨add_nonneg (hR i).1 (mul_nonneg ha hlt),by
      unfold F
      linarith only [mul_le_of_le_one_left hlt hb]⟩
  have ha' : a*(mass P-mass R)=k-mass R := div_mul_cancel₀ _ hgap.ne'
  have hf' : mass F=k := by
    unfold F
    rw [mass_add,mass_scale,mass_sub,ha']
    ring
  have hfin:=take F hf hf'
  unfold F at hfin
  rw [mean_add,mean_scale,mean_sub] at hfin
  have hmul:=mul_neg_of_neg_of_pos hfin hgap
  rw [add_mul,mul_right_comm a,ha'] at hmul
  rw [hc]
  linarith only [hmul,mul_nonpos_of_nonneg_of_nonpos (mass_nn (fun j=>(hR j).1)) hz.le]
variable {b d k x : ℝ}
namespace Touch
variable (h : Touch G w A Q b d k x)
include h

theorem selective (i : V) (hu : k ≤ D A Q i) :
    gain A Q d i < 0 ∧ (D A Q i-k)*N A Q (Splus A Q d) i ≤ -k*gain A Q d i :=
  priority (delta A Q d) (P:=row A Q i) (fun j=>(row_sub h.sc h.qp i j).1)
    h.k0 hu (fun _ hs hm=>h.withdraw hs hm)

theorem low (i : V) (hs : D A Q i<k) :
    gain A Q d i * (x+D A Q i) ≤ d * D A Q i * (k-D A Q i) := by
  have h' := row_sub h.sc h.qp i
  have H := h.smaller _ (residual h')
    (by rw [mass_sub,row_mass,h.mc];linarith only [hs])
  by_cases hz : 0 < D A Q i
  · have hh:=H (by rw [mass_sub,row_mass];linarith only [hz])
    have he:=h.hit
    unfold line at hh he
    rw [law_loss h.sc (i:=i) (fun j=>⟨(h' j).1,le_rfl⟩),mass_sub,row_mass] at hh
    rw [show 1-(mass Q-D A Q i)=x+D A Q i by rw [h.mc,h.xc];ring] at hh
    rw [show 1-mass Q=x by rw [h.mc,h.xc];ring] at he
    unfold gain N delta
    rw [lawMean_sub,mean_const,row_mass]
    linarith only [he,hh,congrArg (fun z=>z*D A Q i) h.dx,
      congrArg (fun z=>z*D A Q i) h.eq_b]
  have hz':D A Q i=0 := le_antisymm (not_lt.mp hz) (h.deg i)
  have he : row A Q i = 0 := by
    have hs' : ∑ j,row A Q i j = 0 := hz'
    exact funext fun j=>(sum_eq_zero_iff_of_nonneg (s:=univ) (f:=row A Q i)
      (fun p _=>(h' p).1)).mp hs' _ (mem_univ j)
  simp [gain,N,he,lawMean,hz']
end Touch

end
end L128.Tariff
#check L128.Tariff.priority
#print axioms L128.Tariff.priority
#check L128.Tariff.Touch.selective
#print axioms L128.Tariff.Touch.selective
#check L128.Tariff.Touch.low
#print axioms L128.Tariff.Touch.low
