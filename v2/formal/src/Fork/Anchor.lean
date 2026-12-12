import Fork.Supply

/- Joint reserves. R or S may have either sign. A sign is needed only
for the factor left over in the applicable branch. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Curve.Reserve
set_option maxHeartbeats 280000
set_option Elab.async false

structure Anchor where
  u : Blend
  v : Blend
  den : ℕ
  left : ℕ
  right : ℕ
  aux : Blend
  shield : Shield

namespace Anchor

def test (s : Stamp) (small up : Bool) (p : Blend) (a : Anchor) :=
  decide (0<a.den) && bounded s a.u && bounded s a.v &&
    Supply.test s up p small ⟨if up then a.u else a.v,a.shield⟩

def R (p : Blend) (a : Anchor) := Blend.sub 16 (.mul 16 2 1 a.u) (.mul 16 a.left a.den (shift p))
def S (p : Blend) (a : Anchor) := Blend.add 16 (.mul 16 2 1 a.v) (.mul 16 a.right a.den (shift p))

def debit (s : Stamp) (up : Bool) (p : Blend) (a : Anchor) :=
  let dd := massPair s (shift p) (shift p)
  if up then Blend.sub s.n
    (.sub s.n (.mul s.n 2 1 (edgePair s p a.u)) (.mul s.n 4 27 dd))
    (.mul s.n a.left a.den (gap s p))
  else Blend.add s.n
    (.add s.n (.mul s.n 2 1 (edgePair s p a.v)) (.mul s.n 4 27 dd))
    (.mul s.n a.right a.den (gap s p))

def charge (s : Stamp) (up : Bool) (p : Blend) (a : Anchor) : List Monomial :=
  let t := shift p
  let f := side up
  [⟨1,1,massPair s (a.R p) (a.S p),gap s p⟩,
   ⟨-1,1,massPair s t (if up then a.S p else a.R p),a.debit s up p⟩,
   ⟨f,2,massPair s t (a.S p),massPair s a.aux (a.R p)⟩,
   ⟨-f,2,massPair s t (a.R p),massPair s a.aux (a.S p)⟩]

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {a : Anchor}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend}

theorem left_mean (hp : 0 < a.den) :
    tot G w r (a.R p)=2*tot G w r a.u-(a.left:ℝ)/a.den*tot G w r (shift p) := by
  rw [R,tot_sub,tot_mul _ _ _ _ (by decide : 0<1),tot_mul _ _ _ _ hp]
  norm_num

theorem right_mean (hp : 0 < a.den) :
    tot G w r (a.S p)=2*tot G w r a.v+(a.right:ℝ)/a.den*tot G w r (shift p) := by
  rw [S,tot_add,tot_mul _ _ _ _ (by decide : 0<1),tot_mul _ _ _ _ hp]
  norm_num

theorem plus (h : Directed G w r s small true p) (ha : a.test s small true p=true)
    (bcl : Selection.Partitions.{u}) :
    0 ≤ total s G w r (a.charge s true p) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,if_true] at ha
  have hp := ha.1.1.1
  have hv : 0 ≤ tot G w r a.v := Finset.sum_nonneg fun i _ => (h.on.sub ha.1.2 i).1
  have hd : 0 ≤ tot G w r (shift p) := by simpa [side] using h.dir
  have hs : 0 ≤ tot G w r (a.S p) := by
    rw [right_mean hp]
    exact add_nonneg (mul_nonneg (by norm_num) hv) (mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd)
  have ht := (Supply.sufficient (a:=⟨a.u,a.shield⟩) h ha.2).cubic h.sel h.on.sc.toScope bcl
  have hh := mul_nonneg hs ht
  apply le_trans hh
  apply le_of_eq
  simp only [charge,single,last,h.pair,debit,if_true,score_sub,score_mul _ hp,
    score_mul _ (by decide : 0<1),score_mul _ (by decide : 0<27),h.gap,h.edge,left_mean hp]
  norm_num [side]
  ring1

theorem minus (h : Directed G w r s small false p) (ha : a.test s small false p=true)
    (bcl : Selection.Partitions.{u}) :
    0 ≤ total s G w r (a.charge s false p) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,if_false] at ha
  have hp := ha.1.1.1
  have hu : 0 ≤ tot G w r a.u := Finset.sum_nonneg fun i _ => (h.on.sub ha.1.1.2 i).1
  have hd : tot G w r (shift p) ≤ 0 := by simpa [side] using h.dir
  have hs : 0 ≤ tot G w r (a.R p) := by
    rw [left_mean hp]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd).trans (mul_nonneg (by norm_num) hu))
  have ht := (Supply.sufficient (a:=⟨a.v,a.shield⟩) h ha.2).cubic h.sel h.on.sc.toScope bcl
  have hh := mul_nonneg hs ht
  apply le_trans hh
  apply le_of_eq
  simp only [charge,single,last,h.pair,debit,Bool.false_eq_true,if_false,score_add,score_mul _ hp,
    score_mul _ (by decide : 0<1),score_mul _ (by decide : 0<27),h.gap,h.edge,right_mean hp]
  norm_num [side]
  ring1

theorem valid (h : Directed G w r s small up p) (ha : a.test s small up p=true)
    (bcl : Selection.Partitions.{u}) :
    0 ≤ total s G w r (a.charge s up p) := by
  cases up
  · exact minus h ha bcl
  · exact plus h ha bcl

end Anchor
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Anchor.valid
