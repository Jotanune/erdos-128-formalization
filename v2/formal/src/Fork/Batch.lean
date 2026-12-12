import Fork.Ticket

namespace L128.Bound23.Price.Fork
open Erdos128 Host Host.Plain Flags Lanes Universal Universal.Terminal Cover
set_option maxHeartbeats 1500000

def signOff (s : Slab) (y : Row) : List Ticket → List Lanes.Term → Bool
  | [],[] => true
  | q::qs,x::xs => q.check s y x && signOff s y qs xs
  | _,_ => false

structure Quote where
  ok : Bool
  y : Row
  fees : List Ticket

def batch (s : Slab) : List Quote → List Lanes.Term → Bool
  | [],xs => xs.isEmpty
  | a::as,xs =>
    a.ok && signOff s a.y a.fees (xs.take a.fees.length) &&
      batch s as (xs.drop a.fees.length)

def range (xs : List Lanes.Term) (l h : ℕ) := (xs.drop l).take (h-l)
universe u
def Span (s : Slab) (xs : List Lanes.Term) (l h : ℕ) : Prop :=
  Paid.{u} s (range xs l h)

variable {s : Slab} {a : Quote} {as : List Quote} {y : Row}
variable {qs : List Ticket} {xs : List Lanes.Term} {l m h : ℕ}
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}

theorem signs (hc : signOff s y qs xs=true) (hl : s.support.lo<s.support.hi)
    (hs : s.panel.hosts=410) (tf : TriangleFree G)
    (hr : Holds s.support (density G w)) (h : 0 ≤ earns tf w y) :
    ∀ x, x ∈ xs → 0 ≤ valueAt s tf w x := by
  induction qs generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons => contradiction
  | cons q qs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [signOff,Bool.and_eq_true] at hc
      intro z hz
      rcases List.mem_cons.mp hz with he|hm
      · subst z; exact Ticket.sound hc.1 hl hs tf hr h
      · exact ih hc.2 z hm

def Promise (s : Slab) (q : Quote) : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} (tf : TriangleFree G)
    (_ : Normalized w) (_ : NoCheapHalf G w (23/1000))
    (_ : Holds s.support (density G w)), q.ok=true → 0 ≤ earns tf w q.y

theorem batch_paid (hc : batch s as xs=true) (hl : s.support.lo<s.support.hi)
    (hs : s.panel.hosts=410) (ha : ∀ a ∈ as, Promise.{u} s a) : Paid.{u} s xs := by
  induction as generalizing xs with
  | nil =>
    cases xs with
    | nil => intro _ _ _ _ _ _ _ _ _ hh; contradiction
    | cons => contradiction
  | cons a as ih =>
    simp only [batch,Bool.and_eq_true] at hc
    intro V _ G w tf hw ce hr x hx
    have he := ha _ List.mem_cons_self tf hw ce hr hc.1.1
    rw [← List.take_append_drop a.fees.length xs] at hx
    rcases List.mem_append.mp hx with hm|hm
    · exact signs hc.1.2 hl hs tf hr he x hm
    · exact ih hc.2 (fun z hz => ha _ (List.mem_cons_of_mem _ hz)) tf hw ce hr x hm

theorem certifies {α : Type*} {f : α → Quote} {ys : List α}
    (hl : s.support.lo<s.support.hi) (hs : s.panel.hosts=410)
    (hp : ∀ y, Promise.{u} s (f y)) (hc : batch s (ys.map f) (range xs l h)=true) :
    Span.{u} s xs l h := by
  refine batch_paid hc hl hs ?_
  intro a ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
  exact hp y

theorem concat (hl : l ≤ m) (hh : m ≤ h)
    (p : Span.{u} s xs l m) (q : Span.{u} s xs m h) :
    Span.{u} s xs l h := by
  intro V _ G w tf hw ce hr x hx
  have he : range xs l h=range xs l m++range xs m h := by
    unfold range
    rw [show h-l=(m-l)+(h-m) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le hl]
  rw [he] at hx
  rcases List.mem_append.mp hx with hm|hm
  · exact p tf hw ce hr x hm
  · exact q tf hw ce hr x hm

theorem completed (p : Span.{u} s xs 0 h) (he : xs.length=h) : Paid.{u} s xs := by
  subst h
  simp only [Span,range,List.drop_zero,Nat.sub_zero,List.take_length] at p
  exact @p

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.certifies
#print axioms L128.Bound23.Price.Fork.concat
