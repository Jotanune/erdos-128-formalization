import Colours.Squares

/-! One code for each order of the new wing. Only the internal edges and incidence with the fixed prefix enter. -/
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

open L128.Balance.Gram (MatrixBlock Booklet catalogue catalogue_valid)

def w03 (u0 u1 u2 : Fin 3) (b01 b02 b12 : Bool) : ℕ :=
  (min (((((u0.val*3+u1.val)*3+u2.val)*2+b01.toNat)*2+b02.toNat)*2+b12.toNat)
    (min (((((u0.val*3+u2.val)*3+u1.val)*2+b02.toNat)*2+b01.toNat)*2+b12.toNat)
    (min (((((u1.val*3+u0.val)*3+u2.val)*2+b01.toNat)*2+b12.toNat)*2+b02.toNat)
    (min (((((u1.val*3+u2.val)*3+u0.val)*2+b12.toNat)*2+b01.toNat)*2+b02.toNat)
    (min (((((u2.val*3+u0.val)*3+u1.val)*2+b02.toNat)*2+b12.toNat)*2+b01.toNat)
    (((((u2.val*3+u1.val)*3+u0.val)*2+b12.toNat)*2+b02.toNat)*2+b01.toNat))))))

def w03v (v : View) (x y z : Fin 6) : ℕ :=
  w03 (v.col x) (v.col y) (v.col z)
    (v.adj x y) (v.adj x z) (v.adj y z)

def w03f (χ : V → Fin 3) (B : Reader V Ω)
    (x y z : Site V Ω) : ℕ :=
  w03 (χ x.1) (χ y.1) (χ z.1)
    (B (y.2 0) x.1 y.1) (B (z.2 0) x.1 z.1) (B (z.2 1) y.1 z.1)

def mark03 (d : Booklet) (v : View) : ℤ :=
  d.word 0 (w03v v 0 1 2) (w03v v 3 4 5)

def w22 (u0 u1 : Fin 3) (a00 a10 a01 a11 b01 : Bool) : ℕ :=
  (min ((((((u0.val*3+u1.val)*2+a00.toNat)*2+a10.toNat)*2+a01.toNat)*2+a11.toNat)*2+b01.toNat)
    ((((((u1.val*3+u0.val)*2+a01.toNat)*2+a11.toNat)*2+a00.toNat)*2+a10.toNat)*2+b01.toNat))

def w22v (v : View) (x y : Fin 6) : ℕ :=
  w22 (v.col x) (v.col y)
    (v.adj 0 x) (v.adj 1 x) (v.adj 0 y) (v.adj 1 y) (v.adj x y)

def w22f (χ : V → Fin 3) (B : Reader V Ω)
    (a b x y : Site V Ω) : ℕ :=
  w22 (χ x.1) (χ y.1)
    (B (x.2 0) a.1 x.1) (B (x.2 1) b.1 x.1) (B (y.2 0) a.1 y.1) (B (y.2 1) b.1 y.1) (B (y.2 2) x.1 y.1)

def mark22 (d : Booklet) (v : View) : ℤ :=
  d.word v.key2 (w22v v 2 3) (w22v v 4 5)

def w41 (u0 : Fin 3) (a00 a10 a20 a30 : Bool) : ℕ :=
  ((((u0.val*2+a00.toNat)*2+a10.toNat)*2+a20.toNat)*2+a30.toNat)

def w41v (v : View) (x : Fin 6) : ℕ :=
  w41 (v.col x)
    (v.adj 0 x) (v.adj 1 x) (v.adj 2 x) (v.adj 3 x)

def w41f (χ : V → Fin 3) (B : Reader V Ω)
    (a b c d x : Site V Ω) : ℕ :=
  w41 (χ x.1)
    (B (x.2 0) a.1 x.1) (B (x.2 1) b.1 x.1) (B (x.2 2) c.1 x.1) (B (x.2 3) d.1 x.1)

def mark41 (d : Booklet) (v : View) : ℤ :=
  d.word v.key4 (w41v v 4) (w41v v 5)

def w12 (u0 u1 : Fin 3) (a00 a01 b01 : Bool) : ℕ :=
  (min ((((u0.val*3+u1.val)*2+a00.toNat)*2+a01.toNat)*2+b01.toNat)
    ((((u1.val*3+u0.val)*2+a01.toNat)*2+a00.toNat)*2+b01.toNat))

def w12v (v : View) (x y : Fin 6) : ℕ :=
  w12 (v.col x) (v.col y)
    (v.adj 0 x) (v.adj 0 y) (v.adj x y)

def w12f (χ : V → Fin 3) (B : Reader V Ω)
    (a x y : Site V Ω) : ℕ :=
  w12 (χ x.1) (χ y.1)
    (B (x.2 0) a.1 x.1) (B (y.2 0) a.1 y.1) (B (y.2 1) x.1 y.1)

def mark12 (d : Booklet) (v : View) : ℤ :=
  d.word v.key1 (w12v v 1 2) (w12v v 3 4)

def w31 (u0 : Fin 3) (a00 a10 a20 : Bool) : ℕ :=
  (((u0.val*2+a00.toNat)*2+a10.toNat)*2+a20.toNat)

def w31v (v : View) (x : Fin 6) : ℕ :=
  w31 (v.col x)
    (v.adj 0 x) (v.adj 1 x) (v.adj 2 x)

def w31f (χ : V → Fin 3) (B : Reader V Ω)
    (a b c x : Site V Ω) : ℕ :=
  w31 (χ x.1)
    (B (x.2 0) a.1 x.1) (B (x.2 1) b.1 x.1) (B (x.2 2) c.1 x.1)

def mark31 (d : Booklet) (v : View) : ℤ :=
  d.word v.key3 (w31v v 3) (w31v v 4)

def w21 (u0 : Fin 3) (a00 a10 : Bool) : ℕ :=
  ((u0.val*2+a00.toNat)*2+a10.toNat)

def w21v (v : View) (x : Fin 6) : ℕ :=
  w21 (v.col x)
    (v.adj 0 x) (v.adj 1 x)

def w21f (χ : V → Fin 3) (B : Reader V Ω)
    (a b x : Site V Ω) : ℕ :=
  w21 (χ x.1)
    (B (x.2 0) a.1 x.1) (B (x.2 1) b.1 x.1)

def mark21 (d : Booklet) (v : View) : ℤ :=
  d.word v.key2 (w21v v 2) (w21v v 3)

end
end L128.Colours
