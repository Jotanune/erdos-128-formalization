import Chambers.Ledger

namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags Universal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {f : Ticket} {n : ℕ} {west : Bool}

def mix (h : Hot) (t : ℝ) (u : Tile) : ℝ :=
  (1-t)^2*(h.price 0 u:ℝ) + 2*t*(1-t)*(h.price 1 u:ℝ) + t^2*(h.price 2 u:ℝ)

def outside (f : Ticket) (t : ℝ) : ℝ := 2*((1-t)*f.left+t*f.right)

omit [Fintype V] in
lemma mix_eq (hs : f.shape.Valid) (t : ℝ) (G : SimpleGraph V) (r : ℕ → V)
    (u v : V × V) :
    mix f.cook t (sampleFour f.shape.roots G r u v) =
    outside f t * spread f.shape t f.table
      (observation f.shape G r u) (observation f.shape G r v) := by
  let a := sampleFour f.shape.roots G r u v
  have hh (i : ℕ) : f.cook.price i a =
      (f.eval (observation f.shape G r u) (observation f.shape G r v)).node i :=
    cooked hs i a (mask_lt _ _ _ _) (mask_lt _ _ _ _) (mask_lt _ _ _ _) (mask_lt _ _ _ _)
  rw [spread_eq]
  change mix f.cook t a = _
  rw [mix,hh,hh,hh]
  simp only [Ticket.eval,Price3.node,outside,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem mix_mean (hs : f.shape.Valid) (hw : Normalized w) (G : SimpleGraph V)
    (r : ℕ → V) (x : ℝ) :
    onFour f.shape.roots G w r (mix f.cook (f.shape.time (density G w))) =
    outside f (f.shape.time (density G w)) *
      ((toll f.shape)^2 * val (estimate f.shape G w r x) f.poly) := by
  let τ := f.shape.time (density G w)
  let F (u v : V × V) := mix f.cook τ (sampleFour f.shape.roots G r u v)
  have he : onFour f.shape.roots G w r (mix f.cook τ) =
      lawMean (twin w) (fun u => F u.1 u.2) :=
    (Flags.fubini _ _ F).symm
  rw [he]
  simp only [F,mix_eq hs]
  rw [lawMean_smul,spread_mean hs hw G r x]
  rfl

theorem Accept.positive (a : Accept n west f) (bcl : west = false → Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w target)
    (ht : 0 ≤ f.shape.time (density G w)) (ht' : f.shape.time (density G w) ≤ 1) (r : ℕ → V) :
    0 ≤ onFour n G w r (mix f.cook (f.shape.time (density G w))) := by
  obtain ⟨i,x,hx⟩ := (stack_valid a.valid tf hw r).chamber f.shape
    (fun h => bcl (a.side.symm.trans h)) tf hw ce ht ht'
  rw [← a.roots,mix_mean a.valid hw G r x]
  apply mul_nonneg _ (mul_nonneg (sq_nonneg _) (a.safe hx))
  unfold outside
  exact mul_nonneg zero_le_two (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht') (Nat.cast_nonneg _))
    (mul_nonneg ht (Nat.cast_nonneg _)))

theorem Accept.east (a : Accept n false f) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w target)
    (hr : 59/200 ≤ density G w ∧ density G w ≤ 157107/500000) (r : ℕ → V) :
    0 ≤ onFour n G w r (mix f.cook ((10000*density G w - 2950)/247)) := by
  have h : f.shape.time (density G w) = (10000*density G w - 2950)/247 := by
    norm_num [Shape.time,Shape.lo,Shape.gap,a.side]
  rw [← h]
  exact a.positive (fun _ => bcl) tf hw ce
    (by rw [h];linarith only [hr.1]) (by rw [h];linarith only [hr.2]) r

theorem Accept.western (a : Accept n true f)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w target)
    (hr : 2617/10000 ≤ density G w ∧ density G w ≤ 59/200) (r : ℕ → V) :
    0 ≤ onFour n G w r (mix f.cook ((10000*density G w - 2617)/333)) := by
  have h : f.shape.time (density G w) = (10000*density G w - 2617)/333 := by
    norm_num [Shape.time,Shape.lo,Shape.gap,a.side]
  rw [← h]
  exact a.positive (by simp) tf hw ce
    (by rw [h];linarith only [hr.1]) (by rw [h];linarith only [hr.2]) r

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.mix_mean
#print axioms L128.Bound23.Price.Chambers.Accept.east
#print axioms L128.Bound23.Price.Chambers.Accept.western
