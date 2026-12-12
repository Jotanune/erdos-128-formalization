import Verify.ReadFiber

/-! Lower affine envelope for a probability distribution on global six-slot states.
Rational data share a positive denominator. Counts are out of 20 triples. -/
namespace L128.Residual

structure Point where
  idx : Nat
  count : Nat
  residue : Nat

structure Table where
  den : Nat
  intercept : Nat
  slope : Nat
  globals : List Point
  lows : List (Nat × Nat)

def pointCheck (a b : Nat) (p : Point) : Bool :=
  decide (p.count ≤ 20 ∧ 20*a + b * p.count ≤ 20*p.residue)
def check (t : Table) : Bool :=
  decide (0 < t.den) && t.globals.all (pointCheck t.intercept t.slope) &&
    t.lows.all (fun v => decide (0 < v.2))

noncomputable section
abbrev Weights := Nat → ℝ
def mean {ι : Type} (f : ι → ℝ) : List ι → ℝ
  | [] => 0
  | x::xs => f x + mean f xs

def mass (P : Weights) (s : List Point) := mean (fun v => P v.idx) s
def hval (P : Weights) (s : List Point) := mean (fun v => P v.idx * v.count / 20) s
def residual (P : Weights) (s : List Point) := mean (fun v => P v.idx * v.residue) s

def payout (t : Table) (P L : Weights) :=
  (residual P t.globals + mean (fun x => L x.1 * (x.2 : ℝ)) t.lows) / t.den

theorem support {a b : Nat} {s : List Point} (hc : s.all (pointCheck a b) = true)
    (P : Weights) (hp : ∀ i, 0 ≤ P i) :
    (a:ℝ)*mass P s + (b:ℝ)*hval P s ≤ residual P s := by
  induction s with
  | nil => simp [mass, hval, residual, mean]
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    have it := ih hc.2
    have h := hc.1
    simp only [pointCheck,decide_eq_true_eq] at h
    have h' : (20:ℝ)*a + b*v.count ≤ 20*(v.residue:ℝ) := by exact_mod_cast h.2
    unfold mass hval residual at it ⊢
    simp only [mean]
    linarith only [it,mul_le_mul_of_nonneg_left h' (hp v.idx)]

theorem lower {t : Table} (hc : check t = true)
    (P L : Weights) (hp : ∀ i, 0 ≤ P i) (hl : ∀ i, 0 ≤ L i)
    (hm : mass P t.globals = 1) :
    (t.intercept:ℝ)/t.den + (t.slope:ℝ)/t.den * hval P t.globals ≤ payout t P L := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd : (0:ℝ) < t.den := by exact_mod_cast hc.1.1
  have hs := support hc.1.2 P hp
  rw [hm,mul_one] at hs
  have hv (xs : List (Nat × Nat)) : 0 ≤ mean (fun x => L x.1 * (x.2 : ℝ)) xs := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => exact add_nonneg (mul_nonneg (hl _) (Nat.cast_nonneg _)) ih
  unfold payout
  rw [div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (hs.trans (le_add_of_nonneg_right (hv _))) hd.le

end
open Lean Elab
open L128.Fiber.Reader

def parseTable (b : ByteArray) : M Expr := do
  let head ← readArgs b 3
  let mut gs := #[]
  for i in [:1031] do
    gs := gs.push (mkApp3 (mkConst ``Point.mk) (mkRawNatLit i)
      (mkRawNatLit (← read b)) (mkRawNatLit (← read b)))
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
  let mk := mkApp2 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
  let mut ls := mkApp (mkConst ``List.nil [.zero]) ty
  for i in [:4620] do
    let x := mkApp2 mk (mkRawNatLit i) (mkRawNatLit (← read b))
    ls := mkApp3 (mkConst ``List.cons [.zero]) ty x ls
  unless (← get) == b.size do throw "Trailing residual data"
  return mkApp2 (mkAppN (mkConst ``Table.mk) head) (listOf ``Point gs) ls

elab "residualData% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (parseTable bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end L128.Residual
