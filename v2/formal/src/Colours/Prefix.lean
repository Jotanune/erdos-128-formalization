import Colours.Marks

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Flags
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

variable {θ : V → ℝ}

variable (χ : V → Fin 3) (B : Reader V Ω) (a b c d e f g : Site V Ω)
omit [Fintype V] [Fintype Ω] in
theorem six_0 : six a b c d e f 0=a := rfl

omit [Fintype V] [Fintype Ω] in
theorem six_1 : six a b c d e f 1=b := rfl

omit [Fintype V] [Fintype Ω] in
theorem six_2 : six a b c d e f 2=c := rfl

omit [Fintype V] [Fintype Ω] in
theorem six_3 : six a b c d e f 3=d := rfl

omit [Fintype V] [Fintype Ω] in
theorem six_4 : six a b c d e f 4=e := rfl

omit [Fintype V] [Fintype Ω] in
theorem six_5 : six a b c d e f 5=f := rfl

omit [Fintype V] [Fintype Ω] in
theorem fixed_1 : (view χ B (six a b c d e f)).key1=(view χ B (six a g g g g g)).key1 := by
  simp only [View.key1,view,six_0]

omit [Fintype V] [Fintype Ω] in
theorem fixed_2 : (view χ B (six a b c d e f)).key2=(view χ B (six a b g g g g)).key2 := by
  simp only [View.key2,view,six_0,six_1,
    max_eq_right (show (0:Fin 6)≤1 by decide),min_eq_left (show (0:Fin 6)≤1 by decide)]

omit [Fintype V] [Fintype Ω] in
theorem fixed_3 : (view χ B (six a b c d e f)).key3=(view χ B (six a b c g g g)).key3 := by
  simp only [View.key3,view,six_0,six_1,six_2,
    max_eq_right (show (0:Fin 6)≤1 by decide),min_eq_left (show (0:Fin 6)≤1 by decide),
    max_eq_right (show (0:Fin 6)≤2 by decide),min_eq_left (show (0:Fin 6)≤2 by decide),
    max_eq_right (show (1:Fin 6)≤2 by decide),min_eq_left (show (1:Fin 6)≤2 by decide)]

omit [Fintype V] [Fintype Ω] in
theorem fixed_4 : (view χ B (six a b c d e f)).key4=(view χ B (six a b c d g g)).key4 := by
  simp only [View.key4,view,six_0,six_1,six_2,six_3,
    max_eq_right (show (0:Fin 6)≤1 by decide),min_eq_left (show (0:Fin 6)≤1 by decide),
    max_eq_right (show (0:Fin 6)≤2 by decide),min_eq_left (show (0:Fin 6)≤2 by decide),
    max_eq_right (show (0:Fin 6)≤3 by decide),min_eq_left (show (0:Fin 6)≤3 by decide),
    max_eq_right (show (1:Fin 6)≤2 by decide),min_eq_left (show (1:Fin 6)≤2 by decide),
    max_eq_right (show (1:Fin 6)≤3 by decide),min_eq_left (show (1:Fin 6)≤3 by decide),
    max_eq_right (show (2:Fin 6)≤3 by decide),min_eq_left (show (2:Fin 6)≤3 by decide)]

omit [Fintype V] [Fintype Ω] in
theorem fixed_5 : (view χ B (six a b c d e f)).key5=(view χ B (six a b c d e g)).key5 := by
  simp only [View.key5,view,six_0,six_1,six_2,six_3,six_4,
    max_eq_right (show (0:Fin 6)≤1 by decide),min_eq_left (show (0:Fin 6)≤1 by decide),
    max_eq_right (show (0:Fin 6)≤2 by decide),min_eq_left (show (0:Fin 6)≤2 by decide),
    max_eq_right (show (0:Fin 6)≤3 by decide),min_eq_left (show (0:Fin 6)≤3 by decide),
    max_eq_right (show (0:Fin 6)≤4 by decide),min_eq_left (show (0:Fin 6)≤4 by decide),
    max_eq_right (show (1:Fin 6)≤2 by decide),min_eq_left (show (1:Fin 6)≤2 by decide),
    max_eq_right (show (1:Fin 6)≤3 by decide),min_eq_left (show (1:Fin 6)≤3 by decide),
    max_eq_right (show (1:Fin 6)≤4 by decide),min_eq_left (show (1:Fin 6)≤4 by decide),
    max_eq_right (show (2:Fin 6)≤3 by decide),min_eq_left (show (2:Fin 6)≤3 by decide),
    max_eq_right (show (2:Fin 6)≤4 by decide),min_eq_left (show (2:Fin 6)≤4 by decide),
    max_eq_right (show (3:Fin 6)≤4 by decide),min_eq_left (show (3:Fin 6)≤4 by decide)]

omit [Fintype V] [Fintype Ω] in
theorem fixed_J : (view χ B (six a b c d e f)).keyJ=(view χ B (six g b c g g g)).keyJ := by
  simp only [View.keyJ,view,six_1,six_2,
    max_eq_right (show (1:Fin 6)≤2 by decide),min_eq_left (show (1:Fin 6)≤2 by decide)]

end
end L128.Colours
#print axioms L128.Colours.fixed_5
