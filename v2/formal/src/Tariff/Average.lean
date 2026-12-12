import Tariff.Contact

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
open Filter Topology
open Universal (Subweight)
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w Q P F : V → ℝ} {A : V → V → ℝ}

variable {f g : V → ℝ} {a b d k x : ℝ}

theorem mono (hq : ∀ i,0 ≤ Q i)
    (hfg : ∀ i,0 < Q i → f i ≤ g i) : lawMean Q f ≤ lawMean Q g := by
  refine sum_le_sum fun i _=>?_
  rcases (hq i).eq_or_lt with h|h
  · rw [←h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hfg i h) h.le

theorem positive (hq : ∀ i,0 ≤ Q i) (h : ∀ i,0 < Q i → 0 ≤ f i) : 0 ≤ lawMean Q f := by
  have hh:=mono (f:=fun _=>0) hq h
  rwa [mean_const,mul_zero] at hh

theorem negative (hq : ∀ i,0 ≤ Q i) (h : ∀ i,0 < Q i → f i ≤ 0) : lawMean Q f ≤ 0 := by
  have hh:=mono (g:=fun _=>0) hq h
  rwa [mean_const,mul_zero] at hh

theorem mass_nn (hq : ∀ i,0 ≤ Q i) : 0 ≤ mass Q := sum_nonneg (fun i _=>hq i)

theorem mass_le (h : ∀ i,P i ≤ Q i) : mass P ≤ mass Q :=
  sum_le_sum fun i _=>h i

omit [Fintype V] in
theorem inside (h : Subweight w Q) (g : Subweight Q F) : Subweight w F :=
  fun i=>⟨(g i).1,(g i).2.trans (h i).2⟩

omit [Fintype V] in
theorem residual (h : Subweight Q F) : Subweight Q (fun i=>Q i-F i) :=
  fun i=>⟨sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩

def row (A : V → V → ℝ) (Q : V → ℝ) (i j : V) := Q j * A i j

theorem row_mass (A : V → V → ℝ) (Q : V → ℝ) (i : V) : mass (row A Q i) = D A Q i := rfl

theorem row_sub (h : Scene G w A) (hn : ∀ i,0 ≤ Q i) (i : V) :
    Subweight Q (row A Q i) := fun _=>
  ⟨mul_nonneg (hn _) (h.lo _ _),mul_le_of_le_one_right (hn _) (h.hi _ _)⟩

theorem row_zero (h : Scene G w A) {i : V} (hs : Subweight (row A Q i) F) :
    E A F=0 := by
  have hit (x : V) (hx : F x ≠ 0) : G.Adj i x := by
    by_contra ht
    have r := (hs x).2
    rw [row,h.off _ _ ht,mul_zero] at r
    exact hx (le_antisymm r (hs x).1)
  exact E_zero h fun a b ha hb hab => h.tf i a b (hit a ha) hab (hit b hb).symm

def N (A : V → V → ℝ) (Q f : V → ℝ) (i : V) := lawMean (row A Q i) f
def times (Q f : V → ℝ) : V → ℝ := fun i=>Q i*f i
theorem N_def (A : V → V → ℝ) (Q f : V → ℝ) : N A Q f=D A (times Q f) := by
  ext i
  exact sum_congr rfl fun j _=>mul_right_comm _ _ _

theorem shift (Q f g : V → ℝ) :
    lawMean Q (fun i=>f i*g i) = lawMean (times Q f) g := by
  simp only [lawMean,times,mul_assoc]

theorem swap (h : Scene G w A) (Q f g : V → ℝ) :
    lawMean Q (fun i=>f i*N A Q g i) = lawMean Q (fun i=>g i*N A Q f i) := by
  rw [shift,shift,N_def,N_def]
  exact J_sym h _ _

theorem commute (h : Scene G w A) (Q f : V → ℝ) :
    lawMean Q (N A Q f) = lawMean Q (fun i=> f i*D A Q i) := by
  rw [N_def,shift]
  exact J_sym h _ _

theorem lawD (h : Scene G w A) (Q : V → ℝ) :
    lawMean Q (N A Q (D A Q)) = lawMean Q (fun i=>(D A Q i)^2) := by
  rw [commute h];simp only [sq]

omit [Fintype V] in
theorem shrink {Q R : V → ℝ} (h : Subweight Q R) (ha : 0 ≤ a) (hu : a ≤ 1) :
    Subweight Q (fun i=>a*R i) :=
  fun i=>⟨mul_nonneg ha (h i).1,(mul_le_of_le_one_left (h i).1 hu).trans (h i).2⟩

theorem proportional (h : Subweight Q F) (hk : 0 ≤ k)
    (hp : 0<mass F) (hr : k ≤ mass F) :
    Subweight Q (fun j=>k/mass F*F j) ∧ mass (fun j=>k/mass F*F j)=k := by
  exact ⟨shrink h (div_nonneg hk hp.le) ((div_le_one hp).mpr hr),
    (mass_scale _ _).trans (div_mul_cancel₀ _ hp.ne')⟩

theorem law_loss (h : Scene G w A) {i : V} (hs : Subweight (row A Q i) F) :
    E A (fun j=>Q j-F j)=E A Q-lawMean F (D A Q) := by
  rw [E_sub h,row_zero h hs,J_sym h,add_zero];rfl

end
end L128.Tariff
#check L128.Tariff.row_zero
#print axioms L128.Tariff.row_zero
#check L128.Tariff.swap
#print axioms L128.Tariff.swap
#check L128.Tariff.commute
#print axioms L128.Tariff.commute
#check L128.Tariff.law_loss
#print axioms L128.Tariff.law_loss
