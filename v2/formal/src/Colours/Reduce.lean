import Colours.Ledger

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
variable {q : Bill}
theorem after2 (h : Setting G w A χ θ p B)
    (hq : ∀ a b : Site V Ω, 0 ≤ lawMean (sample w p) (fun c=>lawMean (sample w p) (fun d=>lawMean (sample w p) (fun e=>lawMean (sample w p) (fun f=>bill χ θ B q (six a b c d e f)))))) :
    Earns w p χ θ B q := by
  unfold Earns
  rw [draws h.norm]
  exact mean_nonnegative h.norm fun a=>mean_nonnegative h.norm fun b=>hq a b

theorem after3 (h : Setting G w A χ θ p B)
    (hq : ∀ a b c : Site V Ω, 0 ≤ lawMean (sample w p) (fun d=>lawMean (sample w p) (fun e=>lawMean (sample w p) (fun f=>bill χ θ B q (six a b c d e f))))) :
    Earns w p χ θ B q := by
  unfold Earns
  rw [draws h.norm]
  exact mean_nonnegative h.norm fun a=>mean_nonnegative h.norm fun b=>mean_nonnegative h.norm fun c=>hq a b c

theorem after4 (h : Setting G w A χ θ p B)
    (hq : ∀ a b c d : Site V Ω, 0 ≤ lawMean (sample w p) (fun e=>lawMean (sample w p) (fun f=>bill χ θ B q (six a b c d e f)))) :
    Earns w p χ θ B q := by
  unfold Earns
  rw [draws h.norm]
  exact mean_nonnegative h.norm fun a=>mean_nonnegative h.norm fun b=>mean_nonnegative h.norm fun c=>mean_nonnegative h.norm fun d=>hq a b c d

theorem after5 (h : Setting G w A χ θ p B)
    (hq : ∀ a b c d e : Site V Ω, 0 ≤ lawMean (sample w p) (fun f=>bill χ θ B q (six a b c d e f))) :
    Earns w p χ θ B q := by
  unfold Earns
  rw [draws h.norm]
  exact mean_nonnegative h.norm fun a=>mean_nonnegative h.norm fun b=>mean_nonnegative h.norm fun c=>mean_nonnegative h.norm fun d=>mean_nonnegative h.norm fun e=>hq a b c d e

theorem afterJ (h : Setting G w A χ θ p B)
    (hq : ∀ a b : Site V Ω, 0 ≤ lawMean (sample w p) (fun c=>lawMean (sample w p) (fun d=>
      lawMean (sample w p) (fun e=>lawMean (sample w p) (fun f=>
        bill χ θ B q (six c a b d e f)))))) :
    Earns w p χ θ B q := by
  unfold Earns
  rw [draws h.norm]
  let m:=sample w p
  let F:=fun a b c=>lawMean m (fun d=>lawMean m (fun e=>lawMean m (fun f=>
        bill χ θ B q (six c a b d e f))))
  have H (a : Site V Ω) : lawMean m (fun c=>lawMean m (fun b=>F a b c)) =
      lawMean m (fun b=>lawMean m (F a b)) := avg_reindex m (fun c b=>F a b c) m
  rw [avg_reindex m (fun c a=>lawMean m (fun b=>F a b c)) m]
  apply mean_nonnegative h.norm
  intro a
  rw [H]
  exact mean_nonnegative h.norm (hq a)

end
end L128.Colours
#print axioms L128.Colours.after2
#print axioms L128.Colours.afterJ
