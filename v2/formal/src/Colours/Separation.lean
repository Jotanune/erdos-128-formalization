import Colours.Dossier

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

def expense (q : Bill) (v : View) : Due :=
  (q v).mul 20000+plain (10^24*(4859-20000*v.edge 0 1))

theorem density_mean (h : Setting G w A χ θ p B) :
    lawMean (iid (sample w p) 6)
      (fun x=>((view χ B x).edge 0 1:ℝ))=rho A w := by
  rw [draws h.norm]
  simp (disch := decide) only [edge_real,six_0,six_1,lawMean_const h.norm,
    h.coin.toss_deg,sample_D h.coin.law]

theorem paid_expense (h : Setting G w A χ θ p B) {q : Bill}
    (hq : Earns w p χ θ B q) (hl : rho A w≤goal) :
    Earns w p χ θ B (expense q) := by
  unfold Earns bill at *
  simp only [expense,pay_add,pay_plain,pay_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_sub,Int.cast_ofNat,lawMean_add,lawMean_smul,lawMean_sub,
    lawMean_const (normalized_iid h.norm 6),density_mean h]
  apply add_nonneg (mul_nonneg (by norm_num) hq)
  apply mul_nonneg (by norm_num)
  unfold goal at hl
  linarith only [hl]

def tally (q : Bill) (v : View) (t : Fin 6 → ℝ) : ℝ :=
  ∑ σ : Order, ∑ τ : Names, (q (v.order σ τ)).pay (t (σ 0))

def Defeats (q : Bill) (v : View) := ∀ t : Fin 6 → ℝ,
  (∀ i,0≤t i ∧ t i≤1) → tally q v t < 0

def Terminal (q : Bill) := ∀ v : View,v.ok → Defeats q v

theorem transfer_defeat {q : Bill} {v : View} (σ : Order) (τ : Names)
    (h : Defeats q (v.order σ τ)) : Defeats q v := by
  intro t ht
  have H := h (fun i=>t (σ i)) (fun i=>ht _)
  have ex : tally q (v.order σ τ) (fun i=>t (σ i))=tally q v t := by
    apply Fintype.sum_equiv (Equiv.mulLeft σ)
    intro s
    apply Fintype.sum_equiv (Equiv.mulRight τ)
    intro r
    rfl
  exact ex ▸ H

theorem mean_sum {I J : Type*} [Fintype I] [Fintype J] (m:I→ℝ) (F:I→J→ℝ) :
    lawMean m (fun x=>∑ j,F x j) = ∑ j,lawMean m (fun x=>F x j) := by
  simp only [lawMean,mul_sum]
  exact sum_comm

theorem law_strict {I : Type*} [Fintype I] {m : I→ℝ}
    (hm : Normalized m) {F:I→ℝ} (hf : ∀ i,F i<0) :
    lawMean m F<0 := by
  obtain ⟨x,_,hx⟩:=exists_positive_mass_le_mean hm (fun x=>(-1)*F x)
  rw [lawMean_smul] at hx
  linarith only [hf x,hx]

theorem impossible (h : Setting G w A χ θ p B) {q : Bill}
    (doneQ : Terminal q)
    (cash : ∀ τ : Names,Earns w p (fun v=>τ (χ v)) θ B q) : False := by
  let m:=iid (sample w p) 6
  let F:=fun x=>tally q (view χ B x) (fun i=>θ (x i).1)
  have hneg : lawMean m F<0 := law_strict (normalized_iid h.norm 6)
    (fun x=>doneQ _ (valid h.coin h.base.tf h.proper x) _ (fun i=>h.profile.range _))
  apply (not_le_of_gt hneg)
  unfold F tally
  rw [mean_sum]
  apply sum_nonneg
  intro σ _
  rw [mean_sum]
  apply sum_nonneg
  intro τ _
  let f:=bill (fun v=>τ (χ v)) θ B q
  have pay : 0 ≤ lawMean m f := cash τ
  rw [← reorder_mean σ w p f] at pay
  simpa only [f,bill,view_reorder] using pay

end
end L128.Colours
#print axioms L128.Colours.paid_expense
#print axioms L128.Colours.transfer_defeat
#print axioms L128.Colours.impossible
