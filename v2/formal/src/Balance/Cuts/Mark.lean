import Balance.Cuts.Third

/- Three possible priorities. For the third, neighbourhoods are ordered
as first, third, second. No disjointness of the entire neighbourhoods
is used. A column only needs to be a subset of one neighbourhood. -/
namespace L128.Balance.Cuts
open Erdos128
open scoped Classical
set_option maxHeartbeats 500000

inductive Rule where
  | one
  | two
  | three

def tag (k : Rule) (a b c : Bool) : ℕ :=
  if a then 1 else
    match k with
    | .one => 0
    | .two => if b then 2 else 0
    | .three => if c then 3 else if b then 2 else 0

def bit (i j : ℕ) : ℤ := if i=j then 1 else 0
def gap (i j : ℕ) : ℤ := 1-3*bit i j

theorem admissible (k : Rule) (a b c : Bool) :
    let j := tag k a b c
    (j=0 ∨ j=1 ∨ j=2 ∨ j=3) ∧ (j=1 → a) ∧ (j=2 → b) ∧ (j=3 → c) := by
  cases k <;> cases a <;> cases b <;> cases c <;> decide

noncomputable section
variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {a b c : V}

def mark (G : SimpleGraph V) (k : Rule) (a b c : V) (x : V) : ℕ :=
  tag k (decide (G.Adj a x)) (decide (G.Adj b x)) (decide (G.Adj c x))

def part (w : V → ℝ) (f : V → ℕ) (i : ℕ) (x : V) := w x*(bit i (f x):ℝ)

variable [Fintype V] {f : V → ℕ} {i : ℕ}
theorem nn (hw : Normalized w) (f : V → ℕ) (i : ℕ) (x : V) : 0 ≤ part w f i x := by
  by_cases he : i=f x
  · simpa [part,bit,he] using hw.1 x
  · simp [part,bit,he]

theorem piece (tf : TriangleFree G) (hw : Normalized w)
    (hd : weightedDegree G w a ≤ 1/3) (hm : ∀ x,f x=i → G.Adj a x) :
    Piece G (part w f i) := by
  refine ⟨nn hw _ _,?_,?_⟩
  · apply le_trans _ hd
    apply Finset.sum_le_sum
    intro x _
    by_cases h : f x=i
    · simp [part,bit,h,hm _ h]
    · simp only [part,bit,if_neg (Ne.symm h),Int.cast_zero,mul_zero]
      split_ifs
      · exact hw.1 x
      · exact le_rfl
  · have he : part w f i=restricted w {x | f x=i} := by
      funext x
      by_cases h : f x=i
      · simp [restricted,part,bit,h]
      · simp [restricted,part,bit,h,Ne.symm h]
    rw [he]
    exact energy_restricted_independent G w _ fun x y hx hy =>
      neighborhood_independent G tf a x y (hm x hx) (hm y hy)

theorem purchase (tf : TriangleFree G) (hw : Normalized w)
    (hd : ∀ i, weightedDegree G w i ≤ 1/3) (hn : ¬Three G w)
    (k : Rule) (a b c : V) :
    let f := mark G k a b c
    let A := part w f 1
    let B := part w f 2
    let C := part w f 3
    let H := part w f 0
    0 ≤ contribution G A H+contribution G B H+contribution G C H-mass H*mass H := by
  let f := mark G k a b c
  have ha (x : V) : (f x=0 ∨ f x=1 ∨ f x=2 ∨ f x=3) ∧
      (f x=1 → G.Adj a x) ∧ (f x=2 → G.Adj b x) ∧ (f x=3 → G.Adj c x) := by
    simpa only [mark,f,decide_eq_true_eq] using admissible k
      (decide (G.Adj a x)) (decide (G.Adj b x)) (decide (G.Adj c x))
  refine thirds hw hn (piece tf hw (hd a) (fun x => (ha x).2.1))
    (piece tf hw (hd b) (fun x => (ha x).2.2.1)) (piece tf hw (hd c) (fun x => (ha x).2.2.2))
    (nn hw f 0) ?_
  intro x
  rcases (ha x).1 with e|e|e|e <;> norm_num [part,bit,show mark G k a b c x=_ from e]

end
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.purchase

