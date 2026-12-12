import Colours.Price

/-! The threshold is chosen once. It minimizes over the whole capacity box with no mass constraint on subsequent tests. -/
namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def Independent (G : SimpleGraph V) (U : V → ℝ) : Prop :=
  ∀ i j, 0<U i → 0<U j → ¬ G.Adj i j

variable {b q M : ℝ}

theorem slope_range (h : Scene G w A) (hd : ∀ i,D A w i≤M)
    (hq : 0≤q) (hq' : q≤1) (hp : ∀ i,0≤P i) (hu : ∀ i,0≤U i)
    (hf : ∀ i,P i+U i≤w i) (x : V) :
    0 ≤ slope A w P U q M x ∧ slope A w P U q M x≤M := by
  have H := D_mono h hf x
  unfold D at H
  rw [mean_add] at H
  change D A P x+D A U x≤D A w x at H
  unfold slope
  constructor
  · linarith only [D_nonneg h hp x,D_nonneg h hu x,mul_le_mul_of_nonneg_left (hd x) hq]
  · linarith only [H,D_nonneg h hu x,mul_le_mul_of_nonneg_left (hd x) (sub_nonneg.mpr hq')]

theorem slope_reserve (h : Scene G w A) (hi : Independent G U)
    (hq : 0≤q) (hq' : q≤1) (hp : ∀ i,0≤P i) (hu : ∀ i,0≤U i)
    (hf : ∀ i,P i+U i≤w i) (M : ℝ) (x : V) (hx : 0<U x) :
    slope A w P U q M x ≤ (1-q)*mass P+q*M := by
  have hr : D A U x = 0 := by
    refine sum_eq_zero fun y _=>?_
    rcases (hu y).eq_or_lt with he|he
    · simp [←he]
    · simp [h.off x y (hi x y hx he)]
  have H:=D_mono h (fun i=>(le_add_of_nonneg_right (hu i)).trans (hf i)) x
  unfold slope
  linarith only [hr,mul_le_mul_of_nonneg_left H hq,
    mul_le_mul_of_nonneg_left (D_mass h hp x) (sub_nonneg.mpr hq')]

theorem threshold (h : Scene G w A) (hh : High A w b)
    (hm : 0≤M) (hd : ∀ i,D A w i≤M) (hq : 0≤q) (hq' : q≤1)
    (hp : ∀ i,0≤P i) (hu : ∀ i,0≤U i)
    (hf : ∀ i,P i+U i≤w i) (hl : mass P≤1/2) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ M ∧
      (∀ f, Box U f →
        0≤price A w q P-b+(1/2-mass P)*(T-q*M)+lawMean f (fun i=>slope A w P U q M i-T)) ∧
      (Independent G U → mass P≤M →
        0 ≤ ((1-q)*mass P+q*M-T)*(mass P+mass U-1/2)) := by
  have hlim:=slope_range h hd hq hq' hp hu hf
  rcases le_or_gt (1/2-mass P) (mass U) with enough|short
  · let Q:=(1-q)*mass P+q*M
    let L:=if Independent G U ∧ mass P≤M then Q else M
    have Hpos : 0≤mass P := sum_nonneg fun i _=>hp i
    have hL : 0≤L ∧ L≤M ∧ ∀ x,0<U x → slope A w P U q M x≤L := by
      unfold L
      split_ifs with hc
      · exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hq') Hpos) (mul_nonneg hq hm),
          by unfold Q;linarith only [mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr hq')],
          slope_reserve h hc.1 hq hq' hp hu hf M⟩
      exact ⟨hm,le_rfl,fun x _=>(hlim x).2⟩
    obtain ⟨T,ht,htl,f,fb,fm,cost⟩:=quantile hu (fun x=>(hlim x).1) hL.1 hL.2.2
      (sub_nonneg.mpr hl) enough
    refine ⟨T,ht,htl.trans hL.2.1,?_,?_⟩
    · intro g hg
      have hw : PhysicalHalf w (fun x=>P x+f x) := by
        refine ⟨fun x=>⟨add_nonneg (hp x) (fb x).1,
          (add_le_add le_rfl (fb x).2).trans (hf x)⟩,?_⟩
        change mass _=_
        rw [mass_add,fm]; ring
      have H:=(cost_half h hh hq hq' hw).trans (sufficient h fb fm q M T)
      linarith only [H,cost g hg]
    · intro hi he
      have hQ : L=Q := if_pos ⟨hi,he⟩
      rw [hQ] at htl
      exact mul_nonneg (sub_nonneg.mpr htl) (by linarith only [enough])
  · refine ⟨M,hm,le_rfl,?_,?_⟩
    · intro g hg
      have hc : Box w (fun i=>P i+U i) := fun i=>⟨add_nonneg (hp i) (hu i),hf i⟩
      have H:=can_complete h hh hd hq hq' hc (by rw [mass_add]; linarith only [short])
      rw [deficient h P U q M] at H
      have he : lawMean U (fun i=>slope A w P U q M i-M)≤lawMean g (fun i=>slope A w P U q M i-M) :=
        sum_le_sum fun i _=>mul_le_mul_of_nonpos_right (hg i).2 (sub_nonpos.mpr (hlim i).2)
      linarith only [H,he]
    · intro _ he
      apply mul_nonneg_of_nonpos_of_nonpos
      · linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hq')]
      · linarith only [short]

end
end L128.Colours
#print axioms L128.Colours.slope_range
#print axioms L128.Colours.slope_reserve
#print axioms L128.Colours.threshold
