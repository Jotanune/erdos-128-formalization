import Main_ColoredFamilyForm
open R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode Minimum PentagonGluing

inductive ShoreBranch where
  | either | small | large
  deriving DecidableEq,Inhabited

def ShoreBranch.holds (b:ShoreBranch) (amount quota:ℝ):Prop:=match b with
  | .either=>True | .small=>amount≤quota | .large=>quota≤amount

def needsBranch (k:MarkPrice):ShoreBranch:=match k with
  | .saturated _ | .regime false=>.small
  | .buy true _ _ | .regime true=>.large
  | _=>.either

def ShoreBranch.supports (b:ShoreBranch) (f:Formula):Bool:=match f with
  | .marked q=>needsBranch q==.either || needsBranch q==b
  | _=>true

theorem branch_allowed (b:ShoreBranch) (a t:ℝ) (fit:b.holds a t) (k:MarkPrice) (ok:b.supports (.marked k)=true):
    k.allowed a t:=by
  cases b <;> cases k with
  | threshold m p e=>trivial
  | buy m c r=>cases m <;> simp_all [ShoreBranch.supports,needsBranch,ShoreBranch.holds,MarkPrice.allowed]
  | saturated c=>simp_all [ShoreBranch.supports,needsBranch,ShoreBranch.holds,MarkPrice.allowed]
  | regime h=>cases h <;> simp_all [ShoreBranch.supports,needsBranch,ShoreBranch.holds,MarkPrice.allowed]

def clippedRegion (r:OuterRecord):OuterRecord:={r with xh:=min r.xh (4339/10000),il:=max r.il (411/10000)}

theorem clipped_membership (r:OuterRecord) {x z i L:ℝ} (fit:Forest.InBox (coord4 x z i L) r.box)
    (xh:x≤4339/10000) (il:411/10000≤ i):Forest.InBox (coord4 x z i L) (clippedRegion r).box:=by
  intro k
  fin_cases k
  · have h: (r.xl:ℝ)≤x ∧ x≤(r.xh:ℝ):=fit 0
    change (r.xl:ℝ)≤x ∧ x≤((min r.xh (4339/10000):ℚ):ℝ)
    rw [Rat.cast_min];norm_num only [Rat.cast_div,Rat.cast_ofNat]
    exact ⟨h.1,le_min h.2 xh⟩
  · exact fit 1
  · have h: (r.il:ℝ)≤ i ∧ i≤(r.ih:ℝ):=fit 2
    change ((max r.il (411/10000):ℚ):ℝ)≤ i ∧ i≤(r.ih:ℝ)
    rw [Rat.cast_max];norm_num only [Rat.cast_div,Rat.cast_ofNat]
    exact ⟨max_le h.1 il,h.2⟩
  · exact fit 3

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.branch_allowed
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.clipped_membership
