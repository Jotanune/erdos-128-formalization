import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import PetersenCurve.Market

/- Coordinates of the four parity words.  For each of the three
    coordinates the two prices are complementary pair sums. -/
namespace L128.PetersenCurve.Examples
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def bit (x : Fin 4) (i : Fin 3) : Prop := x.val=0 ∨ x.val=i.val+1
def direct (X : Fin 4 → ℝ) (i : Fin 3) := ∑ x, if bit x i then X x else 0
def reverse (X : Fin 4 → ℝ) (i : Fin 3) := ∑ x, if bit x i then 0 else X x
def toll (X : Fin 4 → ℝ) (i : Fin 3) := min (direct X i) (reverse X i)

theorem opposed (X : Fin 4 → ℝ) (i : Fin 3) :
    (∑ x,X x)=direct X i + reverse X i := by
  unfold direct reverse
  rw [←sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> simp

def three (u v w : ℝ) (i : Fin 3) : ℝ :=
  if i.val=0 then u else if i.val=1 then v else w

theorem scalar {m a b c d : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (ua : a≤m/2) (ub : b≤m/2) (uc : c≤m/2) (ud : d≤m/2) :
    Prices m (a+b+c+d)
      (three (min (a+b) (c+d)) (min (a+c) (b+d)) (min (a+d) (b+c))) := by
  constructor
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [three,le_min_iff] <;> constructor <;> linarith
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [three,min_def] <;> split_ifs <;> linarith
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [three,le_min_iff] <;> constructor <;> linarith
  · intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [three,Fin.sum_univ_succ,min_def] <;> split_ifs <;> linarith
  · intro h
    norm_num [three,Fin.sum_univ_succ,min_def]
    split_ifs <;> linarith
  · intro h
    norm_num [three,Fin.sum_univ_succ,min_def]
    split_ifs <;> linarith

theorem tariffs {X : Fin 4 → ℝ} {m : ℝ} (hx : ∀ i,0 ≤ X i ∧ X i≤m/2) :
    Prices m (∑ i,X i) (toll X) := by
  have P := scalar (hx 0).1 (hx 1).1 (hx 2).1 (hx 3).1 (hx 0).2 (hx 1).2 (hx 2).2 (hx 3).2
  have hm : (∑ i,X i)=X 0+X 1+X 2+X 3 := by simp [Fin.sum_univ_succ];ring
  have E : toll X =
      three (min (X 0+X 1) (X 2+X 3)) (min (X 0+X 2) (X 1+X 3)) (min (X 0+X 3) (X 1+X 2)) := by
    funext i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> norm_num [toll,direct,reverse,bit,three,Fin.sum_univ_succ] <;> rfl
  rwa [hm,E]

end
end L128.PetersenCurve.Examples
#print axioms L128.PetersenCurve.Examples.tariffs

