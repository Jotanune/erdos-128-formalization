import Colours.Prefix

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

def axisFee (T : Table) (v : View) : Due :=
  let q:=2*(v.edge 0 4+v.equal 0 4)-1
  Due.mul ⟨(5*v.edge 0 5+2)*q,(5*v.edge 0 5-2)*q⟩ (T v.key4 0)

theorem axis_earns (h : Setting G w A χ θ p B) (T : Table) :
    Earns w p χ θ B (axisFee T) := by
  apply after4 h
  intro a b c d
  simp only [bill,axisFee,pay_mul]
  simp (disch := decide) only [Due.pay,
    pay_plain,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,label_real,edge_real,equal_real,six_0,six_1,six_2,six_3,six_4,six_5,fixed_4 (g:=a)]
  simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_deg,label_mean h.coin.law]
  apply mul_nonneg (Nat.cast_nonneg _)
  have s:=h.profile.axis a.1
  unfold cap at s
  linarith only [s]

end
end L128.Colours
#print axioms L128.Colours.axis_earns
