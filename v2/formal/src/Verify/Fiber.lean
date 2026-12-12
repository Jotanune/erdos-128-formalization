import Verify.Bernstein

/-! Exact final Farkas identity for a marked probability simplex.
All signed coefficients use a common denominator D. The support multiplier
is s/t and the right hand side is -u/D. Root weights have denominator 6.
No native evaluation, floating point or untrusted truth values are used. -/
namespace L128.Fiber

structure Head where
  den : Nat
  s : Nat
  t : Nat
  u : Nat

structure Coeff where
  pos : Nat
  neg : Nat
  addPos : Nat
  addNeg : Nat

structure Root where
  r : Nat
  m : Nat
  c : Coeff
  lo : Nat
  hi : Nat

structure Cell where
  g : Nat
  c : Coeff
  pg : Nat
  roots : List Root

def lhs (h : Head) (c : Coeff) := h.s*c.pos + h.t*c.addPos
def rhs (h : Head) (c : Coeff) := h.s*c.neg + h.t*c.addNeg

def Root.check (h : Head) (v : Root) : Bool :=
  (lhs h v.c + h.t*v.lo == rhs h v.c + h.t*v.hi)

def totalHi : List Root → Nat
  | [] => 0
  | v::vs => v.m*v.hi + totalHi vs

def totalM : List Root → Nat
  | [] => 0
  | v::vs => v.m + totalM vs

def Cell.check (h : Head) (a : Cell) : Bool :=
  (6*(lhs h a.c + h.t*(a.pg+h.u)) + h.t * totalHi a.roots == 6*rhs h a.c) &&
    (totalM a.roots == 6) && a.roots.all (Root.check h)

def Head.check (h : Head) : Bool :=
  decide (0 < h.den ∧ 0 < h.s ∧ 0 < h.t ∧ 0 < h.u)

def check (h : Head) (xs : List Cell) := h.check && xs.all (Cell.check h)

noncomputable section
abbrev Weights := Nat → ℝ

def RootOK (p : ℝ) (l : Weights) (v : Root) : Prop :=
  0 ≤ l v.r ∧ 6*l v.r ≤ v.m*p

def CellOK (P L : Weights) (a : Cell) : Prop :=
  0 ≤ P a.g ∧ ∀ v ∈ a.roots, RootOK (P a.g) L v

def main (c : Coeff) : ℝ := (c.pos : ℝ) - c.neg
def extra (c : Coeff) : ℝ := (c.addPos : ℝ) - c.addNeg

def row (F : Coeff → ℝ) (L : Weights) : List Root → ℝ
  | [] => 0
  | v::vs => F v.c * L v.r + row F L vs

def atCell (F : Coeff → ℝ) (P L : Weights) (a : Cell) : ℝ :=
  F a.c * P a.g + row F L a.roots

def form (F : Coeff → ℝ) (P L : Weights) : List Cell → ℝ
  | [] => 0
  | a::xs => atCell F P L a + form F P L xs

def mass (P : Weights) : List Cell → ℝ
  | [] => 0
  | a::xs => P a.g + mass P xs

theorem row_bound (h : Head) (p : ℝ) (L : Weights) {vs : List Root}
    (hv : vs.all (Root.check h) = true) (ok : ∀ v ∈ vs, RootOK p L v) :
    6*((h.s:ℝ)*row main L vs + h.t*row extra L vs) ≤ (h.t:ℝ)*totalHi vs*p := by
  induction vs with
  | nil => simp [row,totalHi]
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    have it := ih hv.2 (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    obtain ⟨hl,hu⟩ := ok v List.mem_cons_self
    have he := hv.1
    simp only [Root.check,beq_iff_eq,lhs,rhs] at he
    have hcast := congrArg (fun n : Nat => (n : ℝ)) he
    dsimp only at hcast
    push_cast at hcast
    have eq := congrArg (fun x : ℝ => x * L v.r) hcast
    have hp := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h.t:ℝ)*v.hi)
    have hn := mul_nonneg (by positivity : 0 ≤ (h.t:ℝ)*v.lo) hl
    rw [row,row,totalHi]
    push_cast
    unfold main extra at *
    linarith only [it,eq,hp,hn]

theorem cell_bound (h : Head) (P L : Weights) {a : Cell}
    (hc : a.check h = true) (ok : CellOK P L a) :
    (h.s:ℝ)*atCell main P L a + h.t*atCell extra P L a ≤ -((h.t:ℝ)*h.u)*P a.g := by
  simp only [Cell.check,Bool.and_eq_true,beq_iff_eq,lhs,rhs] at hc
  have hr := row_bound h _ _ hc.2 ok.2
  have hcast := congrArg (fun n : Nat => (n : ℝ)) hc.1.1
  dsimp only at hcast
  push_cast at hcast
  have he := congrArg (fun x : ℝ => x*P a.g) hcast
  have hn := mul_nonneg (by positivity : 0 ≤ (h.t:ℝ)*a.pg) ok.1
  unfold atCell
  unfold main extra at *
  linarith only [he,hn,hr]

theorem bound (h : Head) (P L : Weights) {xs : List Cell} (hc : xs.all (Cell.check h) = true)
    (ok : ∀ a ∈ xs, CellOK P L a) :
    (h.s:ℝ)*form main P L xs + h.t*form extra P L xs ≤ -((h.t:ℝ)*h.u)*mass P xs := by
  induction xs with
  | nil => simp [form,mass]
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    have ha := cell_bound h P L hc.1 (ok a List.mem_cons_self)
    have it := ih hc.2 (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    rw [form,form,mass]
    linarith only [ha,it]

/-- A checked table excludes simultaneous nonnegativity of the two supplied
forms on the labelled simplex. Deriving these forms from a graph, including
the scalar-row aggregation, is a separate mathematical obligation. -/
theorem exclude {h : Head} {xs : List Cell} (hc : check h xs = true)
    (P L : Weights) (ok : ∀ a ∈ xs, CellOK P L a) (hm : mass P xs = 1)
    (hmain : 0 ≤ form main P L xs) (hmore : 0 ≤ form extra P L xs) : False := by
  rw [check,Bool.and_eq_true] at hc
  have hb := bound h P L hc.2 ok
  have hp := hc.1
  simp only [Head.check,decide_eq_true_eq] at hp
  have ht := hp.2.2.1
  have hu := hp.2.2.2
  rw [hm] at hb
  have hpos : 0 < (h.t:ℝ)*h.u := by positivity
  linarith only [hb,hpos, mul_nonneg (Nat.cast_nonneg h.s) hmain,
    mul_nonneg (Nat.cast_nonneg h.t) hmore]

end
end L128.Fiber
#print axioms L128.Fiber.exclude
