import Tariff.Spec
import Bound23.Minimum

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

theorem energy_cont (A : V → V → ℝ) : Continuous (E A) := by
  unfold E J D lawMean
  exact (continuous_finset_sum _ (fun x _=>(continuous_apply x).mul
    (continuous_finset_sum _ (fun y _=>(continuous_apply y).mul continuous_const)))).div_const _

theorem scaling (h : Scene G w A) (Q : V → ℝ) (t : ℝ) :
    E A (fun i=>t*Q i)=t^2*E A Q := by
  rw [E,J_scale,J_sym h,J_scale,E]
  ring

/-- Least mass at which a continuous test becomes nonpositive. -/
theorem contact (φ : (V → ℝ) → ℝ) (hc : Continuous φ)
    {l h : ℝ} (hl : 0 ≤ l)
    (start : ∀ F, Subweight w F → mass F=l → 0 < φ F)
    (hP : Subweight w P) (hlP : l≤mass P) (huP : mass P≤h) (hp : φ P≤0) :
    ∃ Q : V → ℝ, Subweight w Q ∧ l<mass Q ∧ mass Q ≤ h ∧ φ Q = 0 ∧
      ∀ F, Subweight Q F → l≤mass F → mass F<mass Q → 0 < φ F := by
  let C := Set.Icc (0:V→ℝ) w ∩ {F | l≤mass F ∧ mass F≤h ∧ φ F≤0}
  have hm : Continuous (mass : (V→ℝ)→ℝ) := totalMass_continuous
  have cmp : IsCompact C := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hm).inter ((isClosed_le hm continuous_const).inter
    (isClosed_le hc continuous_const)))
  have hC : P ∈ C := ⟨⟨fun i=>(hP i).1,fun i=>(hP i).2⟩,hlP,huP,hp⟩
  obtain ⟨Q,hQ,minimal⟩ := cmp.exists_isMinOn ⟨_,hC⟩ hm.continuousOn
  have hs : Subweight w Q := fun i=>⟨hQ.1.1 i,hQ.1.2 i⟩
  obtain ⟨ha,hb,hq⟩ := hQ.2
  have low : l<mass Q := ha.lt_of_ne (fun he=>(start Q hs he.symm).not_ge hq)
  have he (F : V→ℝ) (hf : Subweight Q F) (hr : l ≤ mass F) (hu : mass F < mass Q) : 0 < φ F := by
    by_contra! hfail
    exact hu.not_ge (minimal (show F∈C from ⟨⟨fun i=>(hf i).1,
      fun i=>(hf i).2.trans (hs i).2⟩,hr,hu.le.trans hb,hfail⟩))
  refine ⟨Q,hs,low,hb,le_antisymm hq ?_,he⟩
  by_contra! hneg
  let r : ℝ → V → ℝ := fun t i=>t*Q i
  have hr : Continuous r := continuous_pi fun _=> continuous_id.mul continuous_const
  have h₁ : r 1=Q := funext fun _=>one_mul _
  have hev : ∀ᶠ t in 𝓝 (1:ℝ), φ (r t)<0 :=
    (hc.comp hr).continuousAt.eventually_lt continuousAt_const (by simpa only [Function.comp_apply,h₁])
  have hlo : ∀ᶠ t in 𝓝 (1:ℝ), l<mass (r t) :=
    continuousAt_const.eventually_lt (hm.comp hr).continuousAt (by simpa only [Function.comp_apply,h₁])
  have hu : ∀ᶠ t in 𝓝[<] (1:ℝ), t<1 := self_mem_nhdsWithin
  obtain ⟨t,ht,ht0,hlt,hd⟩ :=
    (hu.and (((lt_mem_nhds (zero_lt_one (α:=ℝ))).and (hlo.and hev)).filter_mono nhdsWithin_le_nhds)).exists
  have hsub : Subweight Q (r t) := fun i=>⟨mul_nonneg ht0.le (hs i).1,
    mul_le_of_le_one_left (hs i).1 ht.le⟩
  have hm' : mass (r t)<mass Q := by
    rw [show mass (r t)= t*mass Q from mass_scale Q t]
    exact mul_lt_of_lt_one_left (hl.trans_lt low) ht
  exact (he _ hsub hlt.le hm').not_ge hd.le

end
end L128.Tariff
#check L128.Tariff.contact
#print axioms L128.Tariff.contact
