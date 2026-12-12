import Colours.Quantile

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

def price (A : V → V → ℝ) (w : V → ℝ) (q : ℝ) (x : V → ℝ) : ℝ :=
  E A x+q*(E A w-J A x w)
def slope (A : V → V → ℝ) (w P U : V → ℝ) (q M : ℝ) (i : V) : ℝ :=
  D A P i + D A U i/2 - q*D A w i + q*M

variable {q b M : ℝ}

theorem cost_half (h : Scene G w A) (hh : High A w b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hf : PhysicalHalf w f) : b≤price A w q f := by
  have hc : PhysicalHalf w (fun x=>w x-f x) := by
    refine ⟨fun i=>⟨sub_nonneg.mpr (hf.1 i).2,sub_le_self _ (hf.1 i).1⟩,?_⟩
    rw [sum_sub_distrib,h.hw.2,hf.2];norm_num
  have H:=hh _ hc
  rw [E_sub h,J_sym h] at H
  unfold price
  linarith only [mul_le_mul_of_nonneg_left H hq,
    mul_le_mul_of_nonneg_left (hh _ hf) (sub_nonneg.mpr hq')]

theorem price_increase (h : Scene G w A)
    (hd : ∀ i,D A w i≤M) (hq : q ≤ 1)
    (hg : ∀ i, 0≤g i) (hfg : ∀ i,f i+g i≤w i) :
    price A w q (fun i=>f i+g i) ≤ price A w q f+(1-q)*M*mass g := by
  have he : J A f g+E A g≤J A g w := by
    have H : J A g (fun i=>f i+g i)≤J A g w :=
      sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (D_mono h hfg i) (hg i)
    rw [J_sym h g,J_add] at H
    have hn : 0≤J A g g := sum_nonneg fun i _=>mul_nonneg (hg i) (D_nonneg h hg i)
    unfold E
    linarith only [H,hn]
  have hu : J A g w≤mass g*M := by
    rw [←mean_const]
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hd i) (hg i)
  unfold price
  rw [E_add h,J_add]
  linarith only [he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hq)]

theorem can_complete (h : Scene G w A) (hh : High A w b) (hd : ∀ i,D A w i≤M)
    (hq : 0≤q) (hq' : q≤1) (hf : Box w f) (hm : mass f≤1/2) :
    b ≤ price A w q f+(1-q)*M*(1/2-mass f) := by
  let r := (1/2-mass f)/(1-mass f)
  let g:=fun i=>r*(w i-f i)
  have hp : 0 < 1-mass f := by linarith
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hm) hp.le,(div_le_one hp).mpr (by linarith)⟩
  have hg (i : V) : 0 ≤ g i := mul_nonneg hr.1 (sub_nonneg.mpr (hf i).2)
  have hl (i : V) : f i+g i≤w i := by
    unfold g
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (hf i).2) hr.2]
  have hmass : mass g=1/2-mass f := by
    unfold g
    rw [mass_scale,mass_sub,show mass w=1 from h.hw.2]
    exact div_mul_cancel₀ _ hp.ne'
  have hc : PhysicalHalf w (fun i=>f i+g i) := by
    refine ⟨fun i=>⟨add_nonneg (hf i).1 (hg i),hl i⟩,?_⟩
    change mass _=_
    rw [mass_add,hmass]
    ring
  rw [←hmass]
  exact (cost_half h hh hq hq' hc).trans (price_increase h hd hq' hg hl)

theorem slope_read (h : Scene G w A) (q M T : ℝ) (P U f : V → ℝ) :
    lawMean f (fun i=>slope A w P U q M i-T)=
      J A P f + J A f U/2-q*J A f w+mass f*(q*M-T) := by
  have hv : lawMean f (fun i=>D A U i/2)=J A f U/2 := by
    simp only [J,lawMean,mul_div_assoc',sum_div]
  simp only [slope,lawMean_add,lawMean_sub,lawMean_smul,hv,mean_const]
  change J A f P+_ -_ +_ -_=_
  rw [J_sym h f P]
  unfold J
  ring

theorem sufficient (h : Scene G w A)
    (hf : Box U f) (hm : mass f=1/2-mass P) (q M T : ℝ) :
    price A w q (fun i=>P i+f i)≤
      price A w q P+(1/2-mass P)*(T-q*M)+lawMean f (fun i=>slope A w P U q M i-T) := by
  rw [slope_read h,hm]
  unfold price
  rw [E_add h,J_add]
  linarith only [E_mono h (fun i=>(hf i).1) (fun i=>(hf i).2)]

theorem deficient (h : Scene G w A) (P U : V → ℝ) (q M : ℝ) :
    price A w q (fun i=>P i+U i)+(1-q)*M*(1/2-mass (fun i=>P i+U i))=
      price A w q P+(1/2-mass P)*(M-q*M)+lawMean U (fun i=>slope A w P U q M i-M) := by
  rw [slope_read h,mass_add]
  unfold price
  rw [E_add h,J_add]
  unfold E
  ring

end
end L128.Colours
#print axioms L128.Colours.cost_half
#print axioms L128.Colours.price_increase
#print axioms L128.Colours.can_complete
#print axioms L128.Colours.sufficient
#print axioms L128.Colours.deficient
