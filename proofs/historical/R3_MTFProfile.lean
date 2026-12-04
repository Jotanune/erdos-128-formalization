import R3_AllScales
namespace R3Range
open E
def rootBox : Box := (171183757/100000000,171183758/100000000)
def co (j : Fin 4) : E :=
  let x := var 0
  match j.val with
  | 0 => lit (-2)*x+lit 12
  | 1 => lit (-4)*x+lit 28
  | 2 => (lit (-2)*x+lit 32)*x+lit (-124)
  | _ => ((lit (-1)*x+lit 22)*x+lit (-152))*x+lit 332
@[simp] theorem evAdd (f : Fin 4→ℝ) (a b : E) : val f (a+b)=val f a+val f b := rfl
@[simp] theorem evMul (f : Fin 4→ℝ) (a b : E) : val f (a*b)=val f a*val f b := rfl
@[simp] theorem evLit (f : Fin 4→ℝ) (a : ℚ) : val f (lit a)=(a:ℝ) := rfl
@[simp] theorem evVar (f : Fin 4→ℝ) (i : Fin 4) : val f (var i)=f i := rfl
noncomputable def coR (x : ℝ) (j : Fin 4) := val (fun _ => x) (co j)
noncomputable def normalized (x : ℝ) (j : Fin 4) := -(coR x j)/(coR x 3)
def lowTest (j : Fin 4) : E := lit (-1)*co j+lit (-(modeBox j).1)*co 3
def highTest (j : Fin 4) : E := co j+lit (modeBox j).2*co 3

theorem signs : 0<(bounds (fun _ => rootBox) (co 3)).1 ∧
    ∀ j, 0<(bounds (fun _ => rootBox) (lowTest j)).1 ∧
         0<(bounds (fun _ => rootBox) (highTest j)).1 := by native_decide
theorem profileBoxes (x : ℝ) (hx : In rootBox x) (j : Fin 4) :
    In (modeBox j) (normalized x j) := by
  have pos (e : E) (h : 0<(bounds (fun _ => rootBox) e).1) : 0<val (fun _ => x) e := by
    have H := sound e (fun _ => hx)
    exact lt_of_lt_of_le (by exact_mod_cast h) H.1
  have den : 0<coR x 3 := pos _ signs.1
  have lo := pos _ (signs.2 j).1
  have hi := pos _ (signs.2 j).2
  change 0< ((-1:ℚ):ℝ)*coR x j+((-(modeBox j).1:ℚ):ℝ)*coR x 3 at lo
  change 0<coR x j+((modeBox j).2:ℝ)*coR x 3 at hi
  push_cast at lo
  unfold In normalized
  constructor
  · apply (le_div_iff₀ den).mpr
    linarith
  · apply (div_le_iff₀ den).mpr
    linarith
def eqClass (j : Fin 4) (v : Fin 4 → ℝ) : ℝ :=
  match j.val with
  | 0 => 8*v 0+v 1+v 2
  | 1 => 2*v 0+8*v 1+2*v 2
  | 2 => 2*v 0+2*v 1+6*v 2+2*v 3
  | _ => 4*v 2+4*v 3
theorem eigen (x : ℝ) (hx : x^4-26*x^3+232*x^2-812*x+832=0) (j : Fin 4) :
    eqClass j (coR x) = x*coR x j := by
  fin_cases j <;> norm_num [eqClass,coR,co,Fin.val_ofNat] <;> linarith only [hx]
theorem profileBarrier (x t : ℝ) (hx : In rootBox x) (ht : 0≤t) :
    0<val (fun j => clip (t*normalized x j)) regionalGap :=
  allScales _ (profileBoxes x hx) _ ht
#print axioms profileBarrier
end R3Range
