import Accord.Table
import Bound23.CheckPanel

/- A channel is a packed nonnegative affine function of one column.
A plane is the difference of two channels. The primitive can be signed,
while the multiplier appearing in the certificate has an independent sign.
All comparisons include every coordinate in the panel. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Universal Universal.Terminal
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512

def slabWord (s : Slab) (x : Term) (i : ℕ) :=
  ((x.inputs (cells s)) >>> (bits*(i*s.panel.hosts))) % base^book8.size

variable {b : Board} {s : Slab} {x : Term} {i j g : ℕ}

theorem truncate (x n : ℕ) (hj : j < n) :
    digit (x % base^n) j = digit x j := by
  let k := n-(j+1)
  have he : x % base^n + base^j*(base*(base^k * (x/base^n))) = x := by
    rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_add,
        show j+1+k=n by unfold k; omega,Nat.mod_add_div]
  conv_rhs => rw [← he]
  rw [digit,digit,Nat.add_mul_div_left _ _ (pow_pos base_pos _),Nat.add_mul_mod_self_left]

theorem slabWord_digit (s : Slab) (x : Term) (i : ℕ) (hj : j < book8.size) :
    digit (slabWord s x i) j = digit (x.inputs (cells s)) (coord s i j) := by
  rw [slabWord,truncate _ _ hj,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [digit,digit,Nat.div_div_eq_div_mul,coord,pow_add,base]

structure Side where
  key : ℕ
  joint : Bool
  a : ℕ
  c : ℕ

structure Plane where
  plus : Side
  minus : Side

def sideMax : ℕ := 2^120
def divisorMax : ℕ := 2^96
def Side.small (v : Side) := decide (bound*v.a+v.c < sideMax)
def Side.word (b : Board) (v : Side) := b.col v.key v.joint*v.a + ones book8.size*v.c
def Plane.zero : Plane := ⟨⟨0,false,0,0⟩,⟨0,false,0,0⟩⟩
def Plane.flip (f : Plane) : Plane := ⟨f.minus,f.plus⟩

def align (b : Board) (s : Slab) (x : Term) (i g : ℕ) (f : Plane) :=
  f.plus.small && f.minus.small &&
    (slabWord s x i*g + (if x.negative then f.minus else f.plus).word b ==
     ones book8.size*(offset*g) + (if x.negative then f.plus else f.minus).word b)

theorem Side.bounds {v : Side} (h : v.small = true) (b : Board) (hj : j < book8.size) :
    digit (v.word b) j =
      digit (b.col v.key v.joint) j*v.a + v.c ∧ digit (v.word b) j < sideMax := by
  rw [small,decide_eq_true_eq] at h
  have hb : sideMax < base := by decide +kernel
  have hu : bound*v.a < base := lt_of_le_of_lt (Nat.le_add_right _ v.c) (h.trans hb)
  have hc : v.c < base := lt_of_le_of_lt (Nat.le_add_left v.c _) (h.trans hb)
  have h1 (i) (hi : i < book8.size) :
      digit (b.col v.key v.joint*v.a) i + digit (ones book8.size*v.c) i < sideMax := by
    rw [(b.limited _ _).scale hu hi,broadcast hi hc]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (b.limited _ _ _ hi).le) _) h
  rw [word,digit_add hj (fun i hi => (h1 i hi).trans hb)]
  exact ⟨by rw [(b.limited _ _).scale hu hj,broadcast hj hc],h1 j hj⟩

theorem packed_eq {v u : Side} (hv : v.small = true) (hu : u.small = true)
    (hs : s.panel.hosts = book8.size) (hg : g < divisorMax)
    (hi : i < s.panel.nodes) (hj : j < book8.size)
    (h : slabWord s x i*g + v.word b = ones book8.size*(offset*g) + u.word b) :
    digit (x.inputs (cells s)) (coord s i j) * g + digit (v.word b) j =
    offset*g + digit (u.word b) j := by
  have h1 : limit book8.size Vmax (slabWord s x i) := by
    intro k hk
    rw [slabWord_digit _ _ _ hk]
    exact x.input_bound _ _ (coord_lt hi (hs.symm ▸ hk))
  have h2 : Vmax*g+sideMax < base := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left Vmax hg.le) sideMax) (by decide +kernel)
  have h3 : offset*g+sideMax < base := lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left offset hg.le) sideMax) (by decide +kernel)
  have hm : Vmax*g < base := lt_of_le_of_lt (Nat.le_add_right _ _) h2
  have hp : offset*g < base := lt_of_le_of_lt (Nat.le_add_right _ _) h3
  have hd := congrArg (fun z => digit z j) h
  dsimp only at hd
  rw [digit_add hj (by
        intro k hk
        rw [h1.scale hm hk]
        exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right g (h1 _ hk).le)
          (Side.bounds hv b hk).2.le) h2),
      digit_add hj (by
        intro k hk
        rw [broadcast hk hp]
        exact lt_of_le_of_lt (Nat.add_le_add_left (Side.bounds hu b hk).2.le _) h3),
      h1.scale hm hj,broadcast hj hp,slabWord_digit _ _ _ hj] at hd
  exact hd

noncomputable section

def Plane.atHost (b : Board) (f : Plane) (j : ℕ) : ℝ :=
  (digit (f.plus.word b) j:ℝ) - digit (f.minus.word b) j

theorem align_sound {f : Plane} (hs : s.panel.hosts = book8.size) (hg : g < divisorMax)
    (hi : i < s.panel.nodes) (hj : j < book8.size) (h : align b s x i g f = true) :
    (x.primitive (cells s) (coord s i j):ℝ) * g = f.atHost b j := by
  simp only [align,Bool.and_eq_true,beq_iff_eq] at h
  unfold Term.primitive Term.value Plane.atHost
  by_cases hn : x.negative = true
  · rw [if_pos hn,if_pos hn] at h
    rw [if_pos hn]
    push_cast
    have H := congrArg (fun z : ℕ => (z:ℝ)) (packed_eq h.1.2 h.1.1 hs hg hi hj h.2)
    dsimp only at H
    push_cast at H
    linarith only [H]
  · rw [if_neg hn,if_neg hn] at h
    rw [if_neg hn]
    push_cast
    have H := congrArg (fun z : ℕ => (z:ℝ)) (packed_eq h.1.1 h.1.2 hs hg hi hj h.2)
    dsimp only at H
    push_cast at H
    linarith only [H]

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.align_sound

