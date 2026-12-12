import Density.Permutation

/-! A strict negative bound on every finite orbit contradicts the nonnegative expected cost, even with zero weights and coinciding samples. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

theorem orbit_earns {f : Bill} (h : Earns w p B f) :
    Earns w p B (orbit f) := by
  let m:=iid (sample w p) 8
  let q (σ : Order) (x : Draw V Ω) := (f (view B (reorder σ x)):ℝ)
  have he (σ : Order) : 0 ≤ lawMean m (q σ) := by
    have H:=reorder_mean σ w p (fun x=>(f (view B x):ℝ))
    exact H.symm ▸ h
  have hh (x : Draw V Ω) : (orbit f (view B x):ℝ)=∑ σ:Order,q σ x := by
    simp only [orbit,q,view_reorder,Int.cast_sum]
  unfold Earns lawMean
  simp only [hh,mul_sum]
  rw [sum_comm]
  exact sum_nonneg fun σ _=>he σ

theorem reject (h : Stage G w A p B) {f : Bill} (paid : Earns w p B f)
    (neg : Negative f) : False := by
  have H := lawMean_le_on_support (normalized_iid h.norm 8)
    (fun x=>(orbit f (view B x):ℝ)) (-1) (fun x _=>by
      have hh := neg.clean (valid h.coin h.tf x)
      have hi : orbit f (view B x) ≤ -1 := by omega
      change (orbit f (view B x):ℝ) ≤ -1
      exact_mod_cast hi)
  have F : (0:ℝ) ≤ -1 := le_trans (orbit_earns paid) H
  norm_num at F

theorem Kit.threshold {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (ok : Certified.{u}) (sc : Scene G w A) (high : High A w (1/50)) :
    7751/40000 < rho A w := by
  by_contra! h
  obtain ⟨p,B,c⟩:=exists_coins sc
  let stage : Stage G w A p B := ⟨sc,high,h,c⟩
  exact reject stage (Kit.paid hd ok stage) neg

end
end L128.Density
#print axioms L128.Density.orbit_earns
#print axioms L128.Density.Kit.threshold
