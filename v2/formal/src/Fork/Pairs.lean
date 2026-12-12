import Price.Distribution
import Price.Coordinate
import Curve.Main

/- A histogram on an ordered root template. A code is an unordered pair
of signatures and its edge bit. Two positions are independent draws, not
necessarily distinct vertices. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Host.Plain Flags
open scoped Classical
set_option maxHeartbeats 1500000

structure Label where
  a : ℕ
  b : ℕ
  e : Bool
  deriving DecidableEq, BEq

structure Stamp where
  type : ℕ
  graph : ℕ
  n : ℕ
  keys : Array Label
  lookup : Array ℕ

def Stamp.field (s : Stamp) : Field :=
  ⟨4,s.graph,0,0,⟨0,0⟩,⟨0,0⟩,.one⟩

def Stamp.valid (s : Stamp) (a : ℕ) : Bool :=
  each 4 fun i => each 4 fun j =>
    !(a.testBit i && a.testBit j && edge s.graph i j)

def separated (a b : ℕ) : Bool :=
  each 4 fun i => !(a.testBit i && b.testBit i)

def Stamp.read (s : Stamp) (a b : ℕ) (e : Bool) :=
  s.lookup[a+16*b+256*e.toNat]?.getD 0

def Stamp.label (s : Stamp) (i : ℕ) : Label := s.keys[i]?.getD ⟨0,0,false⟩

def Stamp.check (s : Stamp) (a b : ℕ) (e : Bool) : Bool :=
  if s.valid a && s.valid b && (!e || separated a b) then
    let j := s.read a b e
    decide (j<s.n ∧ (s.label j=⟨a,b,e⟩ ∨ s.label j=⟨b,a,e⟩))
  else true

def Stamp.test (s : Stamp) : Bool :=
  decide (s.type<7) && pass (edge s.graph) 4 && (pattern s.field == key s.type) &&
  each 16 (fun a => each 16 (fun b => s.check a b false && s.check a b true))

variable {s : Stamp} {V : Type*} {G : SimpleGraph V} {r : ℕ → V}
variable {w : V → ℝ} {a b i : ℕ} {e : Bool}

theorem Stamp.setup (hs : s.test=true) :
    s.type < 7 ∧ pass (edge s.graph) 4 = true ∧ pattern s.field = key s.type := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  exact ⟨hs.1.1.1,hs.1.1.2,hs.1.2⟩

theorem Stamp.recovers (hs : s.test=true)
    (ha : a<16) (hb : b<16) (hx : s.valid a=true) (hy : s.valid b=true)
    (he : e=true → separated a b=true) :
    let j := s.read a b e
    j<s.n ∧ (s.label j=⟨a,b,e⟩ ∨ s.label j=⟨b,a,e⟩) := by
  simp only [test,Bool.and_eq_true,each_iff] at hs
  have hc : s.check a b e=true := by
    cases e
    · exact (hs.2 a ha b hb).1
    · exact (hs.2 a ha b hb).2
  have hz : (!e || separated a b)=true := by
    cases e
    · rfl
    · exact he rfl
  simpa only [check,hx,hy,hz,Bool.true_and,if_true,decide_eq_true_eq] using hc

noncomputable section

def mask (G : SimpleGraph V) (r : ℕ → V) (x : V) := rootMask 4 G r x

theorem mask_col (G : SimpleGraph V) (r : ℕ → V) (x : V) :
    mask G r x = col (fun i _ => decide (G.Adj (r i) x)) 0 4 :=
  signature (by decide) (fun _ _ => by simp)

theorem mask_lt (G : SimpleGraph V) (r : ℕ → V) (x : V) : mask G r x < 16 := by
  rw [mask_col]; exact col_bound _ 4 _

theorem mask_bit (G : SimpleGraph V) (r : ℕ → V) (x : V) (hi : i < 4) :
    (mask G r x).testBit i = true ↔ G.Adj (r i) x := by
  rw [mask_col,col_bit hi,decide_eq_true_eq]

theorem valid_mask (tf : TriangleFree G) (hr : s.field.matches G r) (x : V) :
    s.valid (mask G r x) = true := by
  simp only [Stamp.valid,each_iff,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    Bool.and_eq_true]
  rintro i hi j hj ⟨⟨hx,hy⟩,hij⟩
  have h₀ := (mask_bit G r x hi).mp hx
  have h₁ := (mask_bit G r x hj).mp hy
  exact tf _ _ _ ((hr i hi j hj).mpr hij) h₁ (G.symm h₀)

theorem separation (tf : TriangleFree G) (r : ℕ → V) {x y : V} (he : G.Adj x y) :
    separated (mask G r x) (mask G r y) = true := by
  simp only [separated,each_iff,Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true]
  rintro i hi ⟨hx,hy⟩
  exact tf _ _ _ ((mask_bit G r x hi).mp hx) he (G.symm ((mask_bit G r y hi).mp hy))

def Stamp.face (s : Stamp) (G : SimpleGraph V) (r : ℕ → V) (z : V × V) :=
  s.read (mask G r z.1) (mask G r z.2) (decide (G.Adj z.1 z.2))

theorem Stamp.faces (hs : s.test=true) (tf : TriangleFree G)
    (hr : s.field.matches G r) (z : V × V) :
    let j := s.face G r z
    let a := mask G r z.1
    let b := mask G r z.2
    let e := decide (G.Adj z.1 z.2)
    j<s.n ∧ (s.label j=⟨a,b,e⟩ ∨ s.label j=⟨b,a,e⟩) :=
  Stamp.recovers hs (mask_lt G r z.1) (mask_lt G r z.2) (valid_mask tf hr z.1) (valid_mask tf hr z.2)
    (fun h => separation tf r (of_decide_eq_true h))

def Stamp.value (s : Stamp) (Q : ℕ → ℕ → ℤ) (t : Tile) : ℤ :=
  Q (s.read t.x t.y t.xy) (s.read t.z t.w t.zw)

variable [Fintype V]

def Stamp.law (s : Stamp) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) :=
  push (Flags.productLaw w w) (s.face G r)

theorem Stamp.mean (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range s.n, s.law G w r i * F i =
      lawMean (Flags.productLaw w w) (fun z => F (s.face G r z)) :=
  push_sum (fun z => (Stamp.faces hs tf hr z).1) _ _

theorem Stamp.quartic (hs : s.test=true) (tf : TriangleFree G) (hr : s.field.matches G r)
    (w : V → ℝ) (Q : ℕ → ℕ → ℤ) :
    onPairs G w r (fun t => (s.value Q t:ℝ)) =
      ∑ i ∈ Finset.range s.n, ∑ j ∈ Finset.range s.n,
        s.law G w r i * s.law G w r j * (Q i j:ℝ) := by
  let W := Flags.productLaw w w
  have hh := pushed_pair W (fun z => (Stamp.faces hs tf hr z).1) (fun i j => (Q i j:ℝ))
  rw [Flags.fubini W W (fun x y => (Q (s.face G r x) (s.face G r y):ℝ))] at hh
  exact hh

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Stamp.quartic
