import Density.SquarePay
import Density.ChargePay

/-! The finite certificate separates a sum of six charges. An unsuccessful cache read produces no score and cannot be accepted. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


open L128.Balance.Gram (Booklet)

structure Kit where
  d0 : Booklet
  d2 : Booklet
  d4 : Booklet
  d6 : Booklet
  s4 : Shelf
  s6 : Shelf

structure Kit.Ready (d : Kit) : Prop where
  ok0 : d.d0.Valid
  ok2 : d.d2.Valid
  ok4 : d.d4.Valid
  ok6 : d.d6.Valid
  marks4 : d.s4.Good false
  marks6 : d.s6.Good true

def Kit.grams (d : Kit) (v : View) : ℤ :=
  square0 d.d0 v + square2 d.d2 v + square4 d.d4 v + square6 d.d6 v

def Kit.score (d : Kit) (v : View) : ℤ :=
  d.grams v + charge4 d.s4 v + charge6 d.s6 v

def Kit.fetch (d : Kit) (v : View) : Option ℤ := do
  let a ← d.s4.fetch (key4 v) (head4 v) (tail4 v)
  let c ← d.s6.fetch (key6 v) (head6 v) Tile.empty
  return d.grams v + a + c

theorem Kit.fetch_score {d : Kit} (hd : d.Ready) {v : View} {z : ℤ}
    (h : d.fetch v=some z) : z=d.score v := by
  cases h₁ : d.s4.fetch (key4 v) (head4 v) (tail4 v) with
  | none => simp [fetch,h₁] at h
  | some a =>
    cases h₂ : d.s6.fetch (key6 v) (head6 v) Tile.empty with
    | none => simp [fetch,h₁,h₂] at h
    | some c =>
      simp only [fetch,h₁,h₂,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at h
      rw [←h,Shelf.fetch_sound hd.marks4 h₁,Shelf.fetch_sound hd.marks6 h₂]
      rfl

universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w : V → ℝ} {Ω : Type v} [Fintype Ω] {p : Ω → ℝ} {B : Reader V Ω}

theorem Kit.paid {d : Kit} (hd : d.Ready) (ok : Certified.{u}) (h : Stage G w A p B) :
    Earns w p B d.score :=
  (((((square_paid0 h hd.ok0).add (square_paid2 h hd.ok2)).add (square_paid4 h hd.ok4)).add
    (square_paid6 h hd.ok6)).add (charge_paid4 ok h hd.marks4)).add
      (charge_paid6 ok h hd.marks6)

end L128.Density
#print axioms L128.Density.Kit.fetch_score
#print axioms L128.Density.Kit.paid
