import Colours.Quota
import Colours.Choices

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

def idxV (v : View) := (v.adj 0 4).toNat+2*(v.adj 1 4).toNat+
  4*(v.adj 2 4).toNat+8*(v.adj 3 4).toNat

def selectV (T : ℕ → Choice) (v : View) : Due :=
  let s:=T v.key4
  quantFee s.amount (s.take (idxV v)) v

theorem selectV_earns (h : Setting G w A χ θ p B) (T : ℕ → Choice) :
    Earns w p χ θ B (selectV T) := by
  apply after4 h
  intro a b c d
  simp (disch := decide) only [bill,selectV,idxV,quant_pay,Int.cast_natCast,
    equal_real,edge_real,adj_draw,six_0,six_1,six_2,six_3,six_4,six_5,fixed_4 (g:=a)]
  apply quant_mean h a.1 (Nat.cast_nonneg _)
  exact fun _=>Choice.limit _ _

end
end L128.Colours
#print axioms L128.Colours.selectV_earns
