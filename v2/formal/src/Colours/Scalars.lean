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

def large (T : Table) (v : View) : Due :=
  plain ((T v.key5 0:ℤ)*(2-5*v.edge 0 5))

def thin (T : Table) (v : View) : Due :=
  plain ((T v.key4 0:ℤ)*(2433-10000*v.edge 4 5))

def tangentFee (T : Table) (v : View) : Due :=
  let x:=v.label 4 0
  let y:=v.label 5 0
  plain ((T v.key4 0:ℤ)*(450*(x*v.edge 4 5)-9*(18*x-2)-60*((3*x-1)*(3*y-1))))

def pairFee (T : Table) (v : View) : Due :=
  plain ((T v.key3 0:ℤ)*(25*((1-2*v.label 3 0)*(v.label 4 0*(v.label 5 1*v.edge 4 5)))-
    v.label 5 1))

theorem large_earns (h : Setting G w A χ θ p B) (T : Table) :
    Earns w p χ θ B (large T) := by
  apply after5 h
  intro a b c d e
  simp (disch := decide) only [bill,large,pay_plain,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,label_real,edge_real,
    six_0,six_3,six_4,six_5,fixed_5 (g:=a)]
  simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_deg]
  have z:=D_cap h.base a.1
  unfold cap at z
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

theorem thin_earns (h : Setting G w A χ θ p B) (T : Table) :
    Earns w p χ θ B (thin T) := by
  apply after4 h
  intro a b c d
  simp (disch := decide) only [bill,thin,pay_plain,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,label_real,edge_real,
    six_0,six_3,six_4,six_5,fixed_4 (g:=a)]
  simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_deg,sample_D h.coin.law]
  have z:=h.base.low
  unfold ceiling at z
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

theorem tangent_earns (h : Setting G w A χ θ p B) (T : Table) :
    Earns w p χ θ B (tangentFee T) := by
  apply after4 h
  intro a b c d
  simp (disch := decide) only [bill,tangentFee,pay_plain,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,label_real,edge_real,
    six_0,six_3,six_4,six_5,fixed_4 (g:=a)]
  simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_deg,
    sample_flow h.coin.law,label_mean h.coin.law]
  apply mul_nonneg (Nat.cast_nonneg _)
  linarith only [tangent h.base h.proper 0]

theorem pair_earns (h : Setting G w A χ θ p B) (T : Table) :
    Earns w p χ θ B (pairFee T) := by
  apply after3 h
  intro a b c
  simp (disch := decide) only [bill,pairFee,pay_plain,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast,label_real,edge_real,
    six_0,six_3,six_4,six_5,fixed_3 (g:=a)]
  simp only [lawMean_add,lawMean_sub,lawMean_smul,mean_right,lawMean_const h.norm,h.coin.toss_both,
    sample_part h.coin.law,label_mean h.coin.law]
  apply mul_nonneg (Nat.cast_nonneg _)
  linarith only [pair_slack h.base h.proper (i:=0) (j:=1) (by decide)]

end
end L128.Colours
#print axioms L128.Colours.large_earns
#print axioms L128.Colours.thin_earns
#print axioms L128.Colours.tangent_earns
#print axioms L128.Colours.pair_earns
