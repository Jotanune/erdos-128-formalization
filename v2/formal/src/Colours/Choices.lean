import Colours.Swaps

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

structure Choice where
  amount : ℕ
  offset : ℕ
  picks : ℕ → ℕ

def Choice.take (s : Choice) (i : ℕ) : ℕ := min s.amount (s.picks i)
def Choice.rate (s : Choice) (i : ℕ) : ℤ := (s.take i:ℤ)-s.offset

theorem Choice.limit (s : Choice) (i : ℕ) :
    0 ≤ (s.take i : ℝ) ∧ (s.take i : ℝ)≤s.amount :=
  ⟨Nat.cast_nonneg _,by exact_mod_cast min_le_left s.amount (s.picks i)⟩

theorem Choice.mix (s : Choice) (i j : ℕ) {t : ℝ} (ht : 0≤t ∧ t≤1) :
    0 ≤ (1-t)*(s.take i:ℝ)+t*(s.take j:ℝ) ∧
    (1-t)*(s.take i:ℝ)+t*(s.take j:ℝ) ≤ s.amount := by
  have ht' := sub_nonneg.mpr ht.2
  obtain ⟨hi,hi'⟩:=s.limit i
  obtain ⟨hj,hj'⟩:=s.limit j
  refine ⟨add_nonneg (mul_nonneg ht' hi) (mul_nonneg ht.1 hj),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hi' ht',mul_le_mul_of_nonneg_left hj' ht.1]

def idxE (v : View) := (v.adj 0 3).toNat+2*(v.adj 1 3).toNat+4*(v.adj 2 3).toNat
def idxJ (v : View) := (v.adj 0 1).toNat+2*(v.adj 0 2).toNat
def idxT (v : View) := 2*(v.adj 0 2).toNat+(v.adj 1 2).toNat

def selectE (T : ℕ → Choice) (v : View) : Due :=
  let s:=T v.key3
  plain (swapFee s.amount (s.rate (idxE v)) v 3 4 5)

def selectJ (T : ℕ → Choice) (v : View) : Due :=
  let s:=T v.keyJ
  ⟨swapFee s.amount (s.rate (4+idxJ v)) v 0 3 4,
   swapFee s.amount (s.rate (idxJ v)) v 0 3 4⟩

def selectToward (T : ℕ → Choice × Choice) (v : View) : Due :=
  let t:=T v.key2
  ⟨swapFee t.1.amount (t.1.rate (idxT v)) v 2 3 4,
   swapFee t.2.amount (t.2.rate (idxT v)) v 2 3 4⟩

omit [Fintype V] [Fintype Ω] in
theorem adj_draw (χ : V → Fin 3) (B : Reader V Ω) (x : Draw V Ω) (i j : Fin 6)
    (h : i≤j) : (view χ B x).adj i j=B ((x j).2 i) (x i).1 (x j).1 := by
  simp only [view,max_eq_right h,min_eq_left h]


theorem selectE_earns (h : Setting G w A χ θ p B) (T : ℕ → Choice) :
    Earns w p χ θ B (selectE T) := by
  apply after3 h
  intro a b c
  simp (disch := decide) only [bill,selectE,idxE,pay_plain,
    swap_cast,Choice.rate,Int.cast_natCast,Int.cast_sub,label_real,edge_real,adj_draw,six_0,six_1,six_2,six_3,six_4,six_5,fixed_3 (g:=a)]
  apply swap_mean h (Nat.cast_nonneg _)
  exact fun _=>Choice.limit _ _

omit [Fintype V] [Fintype Ω] in
theorem prefix_J (a b c d e f : Site V Ω) :
    (view χ B (six a b c d e f)).keyJ=(view χ B (six b b c b b b)).keyJ :=
  fixed_J χ B a b c d e f b

theorem selectJ_earns (h : Setting G w A χ θ p B) (T : ℕ → Choice) :
    Earns w p χ θ B (selectJ T) := by
  apply afterJ h
  intro a b
  simp (disch := decide) only [bill,selectJ,idxJ,Due.pay,
    swap_cast,Choice.rate,Int.cast_natCast,Int.cast_sub,label_real,edge_real,adj_draw,six_0,six_1,six_2,six_3,six_4,six_5,prefix_J,lawMean_const h.norm,swap_affine]
  apply swap_mean h (Nat.cast_nonneg _)
  exact fun x=>Choice.mix _ _ _ (h.profile.range x.1)

theorem selectToward_earns (h : Setting G w A χ θ p B) (T : ℕ → Choice × Choice) :
    Earns w p χ θ B (selectToward T) := by
  apply after2 h
  intro a b
  simp (disch := decide) only [bill,selectToward,idxT,Due.pay,
    swap_cast,Choice.rate,Int.cast_natCast,Int.cast_sub,label_real,edge_real,adj_draw,six_0,six_1,six_2,six_3,six_4,six_5,fixed_2 (g:=a),lawMean_const h.norm]
  simp only [lawMean_add,lawMean_smul]
  obtain ⟨hl,hu⟩:=h.profile.range a.1
  apply add_nonneg
  · apply mul_nonneg (sub_nonneg.mpr hu)
    apply swap_mean h (Nat.cast_nonneg _)
    exact fun _=>Choice.limit _ _
  · apply mul_nonneg hl
    apply swap_mean h (Nat.cast_nonneg _)
    exact fun _=>Choice.limit _ _

end
end L128.Colours
#print axioms L128.Colours.selectE_earns
#print axioms L128.Colours.selectJ_earns
#print axioms L128.Colours.selectToward_earns
