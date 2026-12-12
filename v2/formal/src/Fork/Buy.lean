import Fork.Pole

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Universal.Price Curve.Reserve
open scoped Classical
set_option maxHeartbeats 1500000

structure Buy where
  k : ℤ
  p : Row
  q : Row
  j : ℕ

namespace Buy

def test (b : Buy) : Bool :=
  decide (0 < b.k ∧ b.j<4) && each 16 fun i => decide (0 ≤ atI b.p i ∧ atI b.p i ≤ b.k)

def ones (b : Buy) := pack 16 fun _ => b.k
def diffD (b : Buy) := pack 16 fun i => 2*atI b.p i - b.k
def comp (b : Buy) := pack 16 fun i => b.k - atI b.p i
def marked (b : Buy) := pack 16 fun i => if i.testBit b.j then atI b.p i else 0
def unmarked (b : Buy) := diff 16 b.p b.marked

noncomputable section
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V}
variable {b : Buy}

def mass (b : Buy) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :=
  fun i => localWeight G w r b.p i/(b.k:ℝ)

def pole (b : Buy) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) : Pole :=
  let D := b.mass G w r
  let I := fun i => w i-D i
  let Z := restricted D (neighborSites G (r b.j))
  let U := fun i => D i-Z i
  ⟨2*(∑ i,D i)-1,moment G w r b.q/b.k,∑ i,Z i,density G D,density G I,
      density G w,density G U⟩

theorem positive (hb : b.test=true) : 0 < (b.k:ℝ) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact_mod_cast hb.1.1

theorem purchase (hb : b.test=true) (h : Normalized w) (G : SimpleGraph V) (r : ℕ → V) :
    Subweight w (b.mass G w r) := by
  have hp := positive hb
  simp only [test,Bool.and_eq_true,each_iff,decide_eq_true_eq] at hb
  intro i
  have h₀ : 0 ≤ visible G r b.p i := by
    unfold visible
    exact_mod_cast (hb.2 _ (mask_lt G r i)).1
  have h₁ : visible G r b.p i ≤ (b.k:ℝ) := by
    unfold visible
    exact_mod_cast (hb.2 _ (mask_lt G r i)).2
  exact ⟨div_nonneg (mul_nonneg (h.1 _) h₀) hp.le,
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left h₁ (h.1 i))⟩

theorem side (hb : b.test=true) (bcl : Selection.Partitions.{u})
    (sc : Scope G w) (hi : density G w ≤ 59/200) (r : ℕ → V) :
    (b.pole G w r).Heavy ∨ (b.pole G w r).Light := by
  let D := b.mass G w r
  let I := fun i => w i-D i
  let d := 2*(∑ i,D i)-1
  let Z := restricted D (neighborSites G (r b.j))
  let U := fun i => D i-Z i
  let a := ∑ i,Z i
  have hp : Subweight w D := purchase hb sc.hw G r
  have hs : Split w I D d :=
    ⟨fun i => ⟨sub_nonneg.mpr (hp i).2,sub_le_self _ (hp i).1⟩,hp,
      fun i => sub_add_cancel _ _, by unfold I d;rw [Finset.sum_sub_distrib,sc.hw.2];ring,
      by unfold d;ring⟩
  have hZ : Subweight D Z := by
    intro i
    by_cases h : G.Adj (r b.j) i <;> simp [Z,restricted,neighborSites,h,(hp i).1]
  have hM : Mark G w I D Z U d (1-2*a) (1-2*a+d) :=
    Curve.Reserve.mark G hs hZ (energy_restricted_independent G _ _
      (neighborhood_independent G sc.tf (r b.j)))
  exact Pole.branch bcl sc hi hM _

end
end Buy
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Buy.side
