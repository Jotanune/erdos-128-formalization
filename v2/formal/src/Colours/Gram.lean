import Colours.WingMeans

/-! For a reserve test only the expectation of the matrix entry is nonnegative. It factors from the quantile term because the two intervening draws do not enter that term. -/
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

open L128.Balance.Gram (MatrixBlock Booklet catalogue catalogue_valid)

variable {d u : Booklet}

theorem gram03 (h : Setting G w A χ θ p B) (hd : d.Valid) :
    Earns w p χ θ B (fun v=>plain (mark03 d v)) := by
  unfold Earns
  rw [draws h.norm]
  simp only [bill,pay_plain]
  exact nonneg03 hd

theorem gram22 (h : Setting G w A χ θ p B) (hd : d.Valid) :
    Earns w p χ θ B (fun v=>plain (mark22 d v)) := by
  apply after2 h
  intro a b
  simp only [bill,pay_plain]
  exact nonneg22 hd a b

theorem gram41 (h : Setting G w A χ θ p B) (hd : d.Valid) :
    Earns w p χ θ B (fun v=>plain (mark41 d v)) := by
  apply after4 h
  intro a b c e
  simp only [bill,pay_plain]
  exact nonneg41 hd a b c e

theorem gram12 (h : Setting G w A χ θ p B) (hd : d.Valid) (hu : u.Valid) :
    Earns w p χ θ B (fun v=>⟨mark12 d v,mark12 u v⟩) := by
  unfold Earns
  rw [draws h.norm]
  apply mean_nonnegative h.norm
  intro a
  simp only [bill,Due.pay,six_0,lawMean_add,lawMean_smul]
  obtain ⟨hl,hr⟩:=h.profile.range a.1
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (nonneg12 h hd a))
    (mul_nonneg hl (nonneg12 h hu a))

theorem gram31 (h : Setting G w A χ θ p B) (hd : d.Valid) (hu : u.Valid) :
    Earns w p χ θ B (fun v=>⟨mark31 d v,mark31 u v⟩) := by
  apply after3 h
  intro a b c
  simp only [bill,Due.pay,six_0,lawMean_add,lawMean_smul]
  obtain ⟨hl,hr⟩:=h.profile.range a.1
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (nonneg31 h hd a b c))
    (mul_nonneg hl (nonneg31 h hu a b c))

def testBit (n i : ℕ) := n / 2^i % 2

def reserve (d : Booklet) (n : ℕ) (v : View) : Due :=
  (quantFee 1 (testBit n (v.adj 1 4).toNat) v).mul (mark21 d v)

theorem reserve_earns (h : Setting G w A χ θ p B) (hd : d.Valid) (n : ℕ) :
    Earns w p χ θ B (reserve d n) := by
  apply after2 h
  intro a b
  simp (disch := decide) only [bill,reserve,pay_mul,quant_pay,Int.cast_natCast,Int.cast_one,
    mark21,w21v,col_draw,edge_real,equal_real,adj_draw,six_0,six_1,six_2,six_3,six_4,six_5,fixed_2 (g:=a)]
  simp only [lawMean_smul,mean_right]
  apply mul_nonneg
  · exact square_one hd _ (sample w p) (w21f χ B a b)
  · apply quant_mean h a.1 zero_le_one
    intro x
    refine ⟨Nat.cast_nonneg _,?_⟩
    have H (i : ℕ) : (testBit n i:ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2))
    exact H _

end
end L128.Colours
#print axioms L128.Colours.gram03
#print axioms L128.Colours.gram22
#print axioms L128.Colours.gram41
#print axioms L128.Colours.gram12
#print axioms L128.Colours.gram31
#print axioms L128.Colours.reserve_earns
