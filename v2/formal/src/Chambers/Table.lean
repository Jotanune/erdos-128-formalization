import Chambers.Frames
import Price.Check

namespace L128.Bound23.Price.Chambers
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal Cover
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def slot (h : Field) := if pattern h = 27 then 2 else 4
def matchesBook (h : Field) : Bool :=
  pass (edge h.edges) h.roots && h.roots == 4 && key (slot h) == pattern h

def tray (s : Sheet) (h : Field) (j : ℕ) := (s j)[slot h]?.getD []

def subtotal (rs : List ℕ) (u : Hot) (i : ℕ) : ℤ :=
  (rs.map fun x => (count x:ℤ)*u.price i (dec (Price.value x))).sum

variable {s : Sheet} {h : Field} {j : ℕ}

theorem matches_pass (hh : matchesBook h = true) :
    pass (edge h.edges) h.roots = true ∧ h.roots = 4 := by
  simp only [matchesBook,Bool.and_eq_true,beq_iff_eq] at hh
  exact hh.1

theorem matches_sum (hs : Proof 0 410 s) (hh : matchesBook h = true) (hj : j < 410)
    (F : Tile → ℝ) :
    ((contents h j).map F).sum =
      ((tray s h j).map fun x => (count x:ℝ)*F (dec (Price.value x))).sum := by
  simp only [matchesBook,Bool.and_eq_true,beq_iff_eq] at hh
  have E := hs j (Nat.zero_le _) hj (slot h)
    (by unfold slot;split <;> decide) F
  have eq : arity (slot h) = h.roots := by
    rw [hh.1.2]
    unfold slot
    split <;> decide
  rw [eq,hh.2] at E
  exact E

theorem mix_sum (u : Hot) (t : ℝ) (rs : List ℕ) :
    (rs.map fun x => (count x:ℝ)*mix u t (dec (Price.value x))).sum =
      (1-t)^2*(subtotal rs u 0:ℝ)+2*t*(1-t)*(subtotal rs u 1:ℝ)+t^2*(subtotal rs u 2:ℝ) := by
  induction rs with
  | nil => simp [subtotal]
  | cons r rs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [mix,subtotal,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

theorem interpolation (hs : Proof 0 410 s) (u : Hot) (hh : matchesBook u.field = true)
    (hj : j < 410) (t : ℝ) :
    ((contents u.field j).map (mix u t)).sum =
      (1-t)^2*(subtotal (tray s u.field j) u 0:ℝ)+
      2*t*(1-t)*(subtotal (tray s u.field j) u 1:ℝ)+
      t^2*(subtotal (tray s u.field j) u 2:ℝ) := by
  rw [matches_sum hs hh hj,mix_sum]

theorem charged {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (tf : TriangleFree G) (hw : Normalized w)
    (hm : matchesBook h = true) (F : Tile → ℝ) (x : Lanes.Term)
    {z : Slab} (hz : z.panel.hosts = 410) {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r)
    (price : ∀ i < 410, g * nodeValue z x (Price.time z (density G w)) i =
      r * ((contents h i).map F).sum)
    (physical : ∀ a : ℕ → V, 0 ≤ onFour 4 G w a F) :
    0 ≤ Lanes.valueAt z tf w x := by
  obtain ⟨hp,hn⟩ := matches_pass hm
  have pos : 0 ≤ lawMean (iid w 8) (take G h F) :=
    conditional_four hw hn F (fun a _ => physical a)
  have pay := mul_nonneg (show (0:ℝ) ≤ 40320 by norm_num) pos
  rw [← transport tf w hp (Or.inl hn) F] at pay
  apply from_read tf w hz
  apply nonneg_of_mul_nonneg_right _ hg
  refine (mul_nonneg hr pay).trans_eq ?_
  unfold averaged
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < 410 := Finset.mem_range.mp hi
  rw [mul_left_comm g,price i hi',mul_left_comm r]

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.charged
#print axioms L128.Bound23.Price.Chambers.interpolation
