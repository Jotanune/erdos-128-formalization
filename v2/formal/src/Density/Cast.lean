import Density.Rule

/-! Exact identification of the integer entries, with the same coefficient for ordered mixed products. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}


theorem bit_one (e : Bool) : (bit e:ℝ)=one e := by cases e <;> simp [bit,one]

noncomputable def Price.unit (r : Price) : ℝ := 4*(r.D:ℝ)*96^2

theorem Price.castB {r : Price} (h : 0 < r.D) (e : Bool) (x y : Cell) :
    (r.B e x y:ℝ)=r.unit*atom r.rate (one e) x.occ y.occ := by
  unfold B unit rate atom Cell.occ
  push_cast
  rw [bit_one]
  field_simp
  ring

theorem Price.castC {r : Price} (h : 0 < r.D) (e : Bool) (x y : Cell) :
    (r.C e x y:ℝ)=r.unit*slope r.rate (one e) x.occ y.occ x.step y.step := by
  unfold C unit rate slope Cell.occ Cell.step
  push_cast
  rw [bit_one]
  field_simp
  ring

theorem positive_part (x : ℝ) {y : ℝ} (hy : 0 < y) : max (x/y) 0=max 0 x/y := by
  rcases le_total x 0 with l|u
  · rw [max_eq_left l,max_eq_right (div_nonpos_of_nonpos_of_nonneg l hy.le),zero_div]
  · rw [max_eq_right u,max_eq_left (div_nonneg u hy.le)]

theorem Price.castH {r : Price} (h : 0 < r.D) (e : Bool) (x y : Cell) :
    (r.H e x y:ℝ)=r.unit*major r.rate (one e) x.step y.step := by
  unfold H unit rate major Cell.step
  push_cast
  rw [bit_one,div_mul_div_comm,positive_part _ (by norm_num : (0:ℝ)<96*96),
    positive_part _ (by exact_mod_cast h : (0:ℝ)<r.D)]
  field_simp
  ring

noncomputable def Policy.mix (b : Policy) := (b.a:ℝ)/b.d
noncomputable def Policy.X (b : Policy) (i : ℕ) := (b.read i).occ
noncomputable def Policy.Y (b : Policy) (i : ℕ) := (b.read i).step
noncomputable def Policy.Q (b : Policy) (i : ℕ) : ℝ := (b.read i).q
noncomputable def Policy.P (b : Policy) (i : ℕ) : ℝ := (b.read i).p

theorem Policy.castFour {b : Policy} (h : b.valid=true) (e : Bool) (i j k l : ℕ) :
    (b.four e i j k l:ℝ)=b.price.unit*(b.d:ℝ)^2*
      testRow b.price.rate b.mix (one e) (b.X i) (b.X j) (b.Y i) (b.Y j)
        (b.Q k) (b.P k) (b.Q l) (b.P l) := by
  obtain ⟨⟨hd,_⟩,⟨ha,_⟩,_⟩ := Policy.conditions h
  unfold four testRow mix X Y Q P
  push_cast
  rw [Price.castB hd,Price.castC hd,Price.castH hd]
  field_simp
  ring

end
end L128.Density
#print axioms L128.Density.Price.castB
#print axioms L128.Density.Price.castC
#print axioms L128.Density.Price.castH
#print axioms L128.Density.Policy.castFour
