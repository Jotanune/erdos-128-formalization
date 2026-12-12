import Price.Plan
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank Lanes Universal Universal.Terminal Cover
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def useRule (n : ℕ) (x : Lanes.Term) : Bool := x.group == 4 && decide (x.ident < n)
def readRule (k : ℕ) : Option Rule := direct.toArray[k]?

def checkOne (t : Layout) (ms : Records) (z : Axis) (s : Slab)
    (x : Lanes.Term) (y : Plan) : Bool :=
  match readRule y.rule with
  | none => false
  | some q =>
    y.applies t z s q && each 410 (fun i => y.compare z q x (ms i) i)

def pairs (t : Layout) (ms : Records) (z : Axis) (s : Slab) :
    List Lanes.Term → List Plan → Bool
  | [],[] => true
  | x::xs,y::ys => checkOne t ms z s x y && pairs t ms z s xs ys
  | _,_ => false

universe u

def Paid (s : Slab) (xs : List Lanes.Term) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (tf : TriangleFree G)
     (_ : Normalized w) (_ : NoCheapHalf G w (23/1000))
     (_ : Holds s.support (density G w)) (x : Lanes.Term), x ∈ xs → 0 ≤ valueAt s tf w x

variable {z : Axis} {s : Slab} {x : Lanes.Term}
  {t : Layout} {ms : Records} {y : Plan} {j : ℕ} {xs : List Lanes.Term} {ys : List Plan}

theorem one {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
    (hc : Statistics 0 410 t ms) (h : checkOne t ms z s x y = true)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : Holds s.support (density G w)) :
    0 ≤ valueAt s tf w x := by
  unfold checkOne at h
  cases hR : readRule y.rule with
  | none => rw [hR] at h; contradiction
  | some q =>
    rw [hR,Bool.and_eq_true,each_iff] at h
    have hq : q ∈ direct := by
      rw [readRule,List.getElem?_toArray] at hR
      exact List.mem_of_getElem? hR
    exact nonnegative hq hc h.1 h.2 tf hw ce hr

theorem paid (hc : Statistics 0 410 t ms) (h : pairs t ms z s xs ys = true) :
    Paid s xs := by
  induction xs generalizing ys with
  | nil => intro _ _ _ _ _ _ _ _ _ h₀;contradiction
  | cons x xs ih =>
    cases ys with
    | nil => simp [pairs] at h
    | cons y ys =>
      rw [pairs,Bool.and_eq_true] at h
      intro _ _ _ _ tf hw ce hr a ha
      rcases List.mem_cons.mp ha with he | hm
      · subst a;exact one hc h.1 tf hw ce hr
      · exact ih h.2 tf hw ce hr a hm

def PaidAt (s : Slab) (n : ℕ) (xs : List Lanes.Term) : Prop := Paid.{u} s (xs.filter (useRule n))

theorem PaidAt.append {xs ys : List Lanes.Term} {n : ℕ} (a : PaidAt.{u} s n xs)
    (b : PaidAt.{u} s n ys) : PaidAt.{u} s n (xs++ys) := by
  unfold PaidAt at *
  rw [List.filter_append]
  intro V _ G w tf hw ce hr x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact a tf hw ce hr x hm
  · exact b tf hw ce hr x hm

theorem paidAt {n : ℕ} (hc : Statistics 0 410 t ms)
    (h : pairs t ms z s (xs.filter (useRule n)) ys = true) : PaidAt.{u} s n xs :=
  paid hc h

theorem empty {n : ℕ} (h : xs.filter (useRule n) = []) : PaidAt.{u} s n xs := by
  unfold PaidAt
  rw [h]
  intro _ _ _ _ _ _ _ _ _ he;contradiction

end L128.Bound23.Price
#print axioms L128.Bound23.Price.paidAt
