import Main_ColoredDual
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
noncomputable section

structure NonnegRatio where
  num : ℕ
  den : ℕ
  deriving DecidableEq

def NonnegRatio.value (a : NonnegRatio) : ℝ := (a.num:ℝ)/(a.den:ℝ)
def ratioLE (a b : NonnegRatio) : Bool :=
  decide (0<a.den ∧ 0<b.den ∧ a.num*b.den≤b.num*a.den)

theorem ratioLE_sound {a b : NonnegRatio} (h : ratioLE a b=true) : a.value≤b.value := by
  obtain ⟨ha,hb,cross⟩ := of_decide_eq_true h
  apply (div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)).mpr
  exact_mod_cast cross

structure WindowBox where
  x : NonnegRatio×NonnegRatio
  z : NonnegRatio×NonnegRatio
  i : NonnegRatio×NonnegRatio
  l : NonnegRatio×NonnegRatio
  deriving DecidableEq

def inRange (p : ℝ) (a : NonnegRatio×NonnegRatio) : Prop := a.1.value≤p ∧ p≤a.2.value
def inWindow (v : Fin 4→ℝ) (a : WindowBox) : Prop :=
  inRange (v 0) a.x ∧ inRange (v 1) a.z ∧ inRange (v 2) a.i ∧ inRange (v 3) a.l

def rangeCover (a b : NonnegRatio×NonnegRatio) : Bool := ratioLE b.1 a.1 && ratioLE a.1 a.2 && ratioLE a.2 b.2
def boxCover (a b : WindowBox) : Bool :=
  rangeCover a.x b.x && rangeCover a.z b.z && rangeCover a.i b.i && rangeCover a.l b.l

theorem covers_points {a b : WindowBox} {v : Fin 4→ℝ} (checked : boxCover a b=true) (p : inWindow v a) :
    inWindow v b := by
  have axes := checked
  simp only [boxCover,rangeCover,Bool.and_eq_true] at axes
  have transfer {s t : NonnegRatio×NonnegRatio} {u : ℝ} (g : (ratioLE t.1 s.1=true ∧ ratioLE s.1 s.2=true) ∧ ratioLE s.2 t.2=true) (h : inRange u s) : inRange u t :=
    ⟨(ratioLE_sound g.1.1).trans h.1,h.2.trans (ratioLE_sound g.2)⟩
  exact ⟨transfer axes.1.1.1 p.1, transfer axes.1.1.2 p.2.1,transfer axes.1.2 p.2.2.1,transfer axes.2 p.2.2.2⟩

/-- An arithmetic upper bound on the enlarged box holds on each of its allocated closed leaves. -/
theorem transfer_enclosure {cells : List WindowBox} {parent : WindowBox}
    (checked : cells.all (fun c=>boxCover c parent)=true)
    {F : (Fin 4→ℝ)→ℝ} {M : ℚ} (upper : ∀ v,inWindow v parent→F v≤(M:ℝ)) (negative : M<0)
    {leaf : WindowBox} (member : leaf∈cells) {v : Fin 4→ℝ} (inside : inWindow v leaf) : F v<0 :=
  (upper v (covers_points (List.all_eq_true.mp checked leaf member) inside)).trans_lt (by exact_mod_cast negative)

/-- The order-six certificates operate after the two regional reductions. -/
def retainedBand (v : Fin 4→ℝ) : Prop := v 0≤4339/10000 ∧ 411/10000≤v 2

theorem transfer_regional_enclosure {cells : List WindowBox} {parent : WindowBox}
    (checked : cells.all (fun c=>boxCover c parent)=true)
    {F : (Fin 4→ℝ)→ℝ} {M : ℚ} (upper : ∀ v,inWindow v parent → retainedBand v → F v≤(M:ℝ))
    (negative : M<0) {leaf : WindowBox} (member : leaf∈cells) {v : Fin 4→ℝ}
    (inside : inWindow v leaf) (band : retainedBand v) : F v<0 :=
  (upper v (covers_points (List.all_eq_true.mp checked leaf member) inside) band).trans_lt (by exact_mod_cast negative)

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.ratioLE_sound
#print axioms SparseHalfSuite.ColoredCuts.covers_points
#print axioms SparseHalfSuite.ColoredCuts.transfer_enclosure
#print axioms SparseHalfSuite.ColoredCuts.transfer_regional_enclosure
