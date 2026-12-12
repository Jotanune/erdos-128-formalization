import Operator.Cache

namespace L128.Bound23.Operator
open Universal Erdos128 Host Host.Plain Flags PSD Price
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Quote where
  lo : ℕ
  hi : ℕ
  lower : Packed
  upper : Packed

namespace Parse
open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes

def quotes (b : ByteArray) : M Expr := do
  unless (← read b) == 23084 do throw "Bad quote header"
  let n ← read b
  let mut ds := #[]
  for _ in [:n] do
    ds := ds.push (mkAppN (mkConst ``Quote.mk) #[← number b,← number b,← pack b,← pack b])
  unless (← get) == b.size do throw "Trailing integers"
  return listOf ``Quote ds
elab "operatorQuote% " f:str : term => do
  let bytes ← IO.FS.readBinFile f.getString
  match (quotes bytes).run 0 with
  | .error msg => throwError "{msg}"
  | .ok (e,_) => return e

end Parse

def fits (sheet : Sheet) (s : Stencil) (q : Quote) : Bool :=
  let p := s.pair
  let a := remember p.base p.lower s.left
  let b := remember p.base p.upper s.right
  decide (p.lo = (q.lo:ℚ)/10000 ∧ p.hi = (q.hi:ℚ)/10000) &&
    each 410 fun i =>
      let xs := (sheet i)[p.base.address]?.getD []
      (q.lower.signed i == lines a xs) && (q.upper.signed i == lines b xs)

def confirms (sheet : Sheet) : List Decomp → List Quote → Bool
  | [], [] => true
  | a::xs, b::ys => fits sheet a.stencil b && confirms sheet xs ys
  | _, _ => false

universe u

noncomputable section

def Quote.evaluate (q : Quote) (t : ℝ) (i : ℕ) :=
  linear t (q.lower.signed i) (q.upper.signed i)

def Quote.Valid (q : Quote) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {t : ℝ},
    ∀ tf : TriangleFree G, Normalized w → NoCheapHalf G w (23/1000) →
    0 ≤ t → t ≤ 1 → density G w = linear t (q.lo/10000) (q.hi/10000) →
    0 ≤ ∑ j ∈ Finset.range book8.size, (Terminal.plain tf).P w j * q.evaluate t j

def Approved (qs : List Quote) : Prop := ∀ q ∈ qs, Quote.Valid.{u} q

theorem scale_sum (A B : Tile → ℝ) (t k : ℝ) (xs : List Tile) :
    linear t (xs.map (fun x => k*A x)).sum (xs.map (fun x => k*B x)).sum =
    k*(xs.map (fun x => linear t (A x) (B x))).sum := by
  induction xs with
  | nil => simp [linear]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add k (linear _ _ _),← ih]
    unfold linear; ring

variable {sheet : Sheet} {s : Stencil} {q : Quote}
theorem cash (hs : Proof 0 410 sheet) (hp : s.Valid) (hf : fits sheet s q = true) :
    Quote.Valid.{u} q := by
  intro V _ G w t tf hw ce ht hu he
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,each_iff,beq_iff_eq] at hf
  have hc := hp.2
  simp only [Stencil.test,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hd := hp.1.1
  simp only [Pair.test,Bool.and_eq_true] at hd
  have hh : density G w = linear t s.pair.lo s.pair.hi := by
    rw [hf.1.1,hf.1.2]
    push_cast
    exact he
  have h := physical hp.1 tf hw ce ht hu hh
  refine (mul_nonneg (show (0:ℝ) ≤ 4*s.scale^2 by positivity) h).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi : j < 410 := Finset.mem_range.mp hj
  obtain ⟨hl,hr⟩ := hf.2 j hi
  rw [mul_left_comm,Quote.evaluate,hl,hr,invoice hd.1.1.1 hc.1.2 hs j hi,invoice hd.1.1.1 hc.2 hs j hi]
  exact congrArg (fun x : ℝ => (Terminal.plain tf).P w j * x)
    (scale_sum s.pair.lowerValue s.pair.upperValue t (4*(s.scale:ℝ)^2) (contents s.pair.base.field j)).symm

theorem obtain_all (hs : Proof 0 410 sheet) {ds : List Decomp} {xs : List Quote}
    (ha : ds.all Decomp.test = true) (hb : ds.all (fun d => d.stencil.test) = true)
    (hc : confirms sheet ds xs = true) : Approved.{u} xs := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [Approved]
    | cons => contradiction
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons q qs =>
      simp only [List.all_cons,Bool.and_eq_true,confirms] at ha hb hc
      intro c h
      rcases List.mem_cons.mp h with rfl|h'
      · exact cash hs ⟨decompose ha.1,hb.1⟩ hc.1
      · exact ih ha.2 hb.2 hc.2 c h'

theorem and_merge {xs ys : List Quote} (hx : Approved.{u} xs) (hy : Approved.{u} ys) :
    Approved.{u} (xs ++ ys) := by
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact hx _ h
  · exact hy _ h

end
end L128.Bound23.Operator
#print axioms L128.Bound23.Operator.cash
#print axioms L128.Bound23.Operator.obtain_all
