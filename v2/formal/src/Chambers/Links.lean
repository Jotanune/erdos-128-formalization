import Chambers.Table
import Bound23.West
import Bound23.Central

/-! Exact match with the signed primitive coordinates. On the central
interval the two endpoint multipliers coincide. The equality for the
middle ordinate is checked using integers before the affine restriction. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Host.Plain Flags Universal Universal.Terminal Cover
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
universe u

def inspectB (x : Lanes.Term) (h : Hot) (g j : ℕ) (rs : List ℕ) : Bool :=
  ((g:ℤ)*readCell x 0 j == subtotal rs h 0) &&
  ((g:ℤ)*readCell x 1 j == subtotal rs h 1) &&
  ((g:ℤ)*readCell x 2 j == subtotal rs h 2)

def inspectC (x : Lanes.Term) (h : Hot) (g j : ℕ) (rs : List ℕ) : Bool :=
  let l := subtotal rs h 0
  let m := subtotal rs h 1
  let r := subtotal rs h 2
  (2*m == l+r) && ((g:ℤ)*readCell x 0 j == 12350*l) &&
    ((g:ℤ)*readCell x 1 j == 2743*l+9607*r)

def check (s : Sheet) (b : Bool) (x : Lanes.Term) (h : Hot) (g : ℕ) : Bool :=
  matchesBook h.field && decide (0 < g) &&
  each 410 fun j => (if b then inspectB else inspectC) x h g j (tray s h.field j)

variable {s : Sheet} {h : Hot} {f : Ticket} {g j : ℕ} {u₀ : ℝ} {x₀ : Lanes.Term}

lemma readB (hs : Proof 0 410 s) (hm : matchesBook h.field = true) (hj : j < 410)
    (test : inspectB x₀ h g j (tray s h.field j) = true) (t : ℝ) :
    (g:ℝ)*nodeValue West.slab x₀ t j = 1*((contents h.field j).map (mix h t)).sum := by
  let rs := tray s h.field j
  simp only [inspectB,Bool.and_eq_true,beq_iff_eq] at test
  have l : (g:ℝ)*readCell x₀ 0 j = subtotal rs h 0 := by exact_mod_cast test.1.1
  have m : (g:ℝ)*readCell x₀ 1 j = subtotal rs h 1 := by exact_mod_cast test.1.2
  have r : (g:ℝ)*readCell x₀ 2 j = subtotal rs h 2 := by exact_mod_cast test.2
  rw [three_nodes (by rfl),interpolation hs h hm hj]
  unfold rs at l m r
  rw [← l,← m,← r]
  ring

lemma readC (hs : Proof 0 410 s) (hm : matchesBook h.field = true) (hj : j < 410)
    (test : inspectC x₀ h g j (tray s h.field j) = true) (t : ℝ) :
    (g:ℝ)*nodeValue Central.slab x₀ t j =
      12350*((contents h.field j).map (mix h (9607*t/12350))).sum := by
  let rs := tray s h.field j
  simp only [inspectC,Bool.and_eq_true,beq_iff_eq] at test
  have eq : 2*(subtotal rs h 1:ℝ) = subtotal rs h 0 + (subtotal rs h 2:ℝ) := by
    exact_mod_cast test.1.1
  have l : (g:ℝ)*readCell x₀ 0 j = 12350*(subtotal rs h 0:ℝ) := by exact_mod_cast test.1.2
  have r : (g:ℝ)*readCell x₀ 1 j =
      2743*(subtotal rs h 0:ℝ)+9607*subtotal rs h 2 := by exact_mod_cast test.2
  have m : (subtotal rs h 1:ℝ) = (subtotal rs h 0+(subtotal rs h 2:ℝ))/2 := by linarith
  rw [two_nodes (by rfl),interpolation hs h hm hj]
  unfold rs at l m r
  rw [mul_add,mul_left_comm (g:ℝ),mul_left_comm (g:ℝ),l,r,m]
  ring

lemma windowB {r : ℝ} (hr : Holds West.slab.support r) :
    2617/10000 ≤ r ∧ r ≤ 59/200 ∧ time West.slab r = (10000*r-2617)/333 := by
  have hl := hr.1
  have hu := hr.2
  change ((2617/10000:ℚ):ℝ) ≤ r at hl
  change r ≤ ((59/200:ℚ):ℝ) at hu
  refine ⟨by simpa using hl,by simpa using hu,?_⟩
  change (r-((2617/10000:ℚ):ℝ))/(((59/200:ℚ):ℝ)-((2617/10000:ℚ):ℝ))=_
  push_cast
  ring

lemma windowC {r : ℝ} (hr : Holds Central.slab.support r) :
    59/200 ≤ r ∧ r ≤ 157107/500000 ∧
      9607*time Central.slab r/12350 = (10000*r-2950)/247 := by
  have hl := hr.1
  have hu := hr.2
  change ((59/200:ℚ):ℝ) ≤ r at hl
  change r ≤ ((157107/500000:ℚ):ℝ) at hu
  refine ⟨by simpa using hl,by simpa using hu,?_⟩
  change 9607*((r-((59/200:ℚ):ℝ))/(((157107/500000:ℚ):ℝ)-((59/200:ℚ):ℝ)))/12350=_
  push_cast
  ring

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem paidB (hs : Proof 0 410 s) (accept : Accept 4 true f)
    (test : check s true x₀ f.cook g = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds West.slab.support (density G w)) :
    0 ≤ Lanes.valueAt West.slab tf w x₀ := by
  simp only [check,if_true,Bool.and_eq_true,each_iff,decide_eq_true_eq] at test
  obtain ⟨⟨hm,hg⟩,hj⟩ := test
  obtain ⟨hl,hu,he⟩ := windowB hr
  apply charged tf hw hm (mix f.cook (time West.slab (density G w))) x₀ rfl
    (g:=g) (r:=1) (by exact_mod_cast hg) zero_le_one
  · exact fun i hi => readB hs hm hi (hj i hi) _
  · rw [he];exact accept.western tf hw ce ⟨hl,hu⟩

theorem paidC (bcl : Selection.Partitions.{u}) (hs : Proof 0 410 s)
    (accept : Accept 4 false f) (test : check s false x₀ f.cook g = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds Central.slab.support (density G w)) :
    0 ≤ Lanes.valueAt Central.slab tf w x₀ := by
  simp only [check,Bool.false_eq_true,if_false,Bool.and_eq_true,each_iff,decide_eq_true_eq] at test
  obtain ⟨⟨hm,hg⟩,hj⟩ := test
  obtain ⟨hl,hu,he⟩ := windowC hr
  apply charged tf hw hm (mix f.cook (9607*time Central.slab (density G w)/12350)) x₀ rfl
    (g:=g) (r:=12350) (by exact_mod_cast hg) (by norm_num)
  · exact fun i hi => readC hs hm hi (hj i hi) _
  · rw [he];exact accept.east bcl tf hw ce ⟨hl,hu⟩

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.paidB
#print axioms L128.Bound23.Price.Chambers.paidC
