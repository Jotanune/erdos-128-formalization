import Price.Atlas
import Price.Moment

/- Tables of integral moments indexed by host and by (field,mark).
   An entry is used only after checking both the type and the key. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Location where
  id : ℕ
  mark : ℕ
  address : ℕ

abbrev Layout := Array Location
abbrev Lines := Array (Vec ℤ)
def lookup (t : Layout) (i : ℕ) := t[i]?.getD ⟨0,0,45⟩
def fetch (m : Lines) (i : ℕ) := m[i]?.getD Vec.zero
def wideInt (x i : ℕ) : ℤ :=
  ((x >>> (80*i)) % 1208925819614629174706176 : ℕ) - (604462909807314587353088:ℤ)
def fromWord (b : ℕ) : Vec ℤ :=
  ⟨wideInt b 0,wideInt b 1,wideInt b 2,wideInt b 3,wideInt b 4,wideInt b 5,wideInt b 6,wideInt b 7⟩
def fromSlot (b : ℕ) : Location := ⟨b/360,(b/45)%8,b%45⟩
def unpackTable {A : Type} (size bits step : Nat) (get : Nat → A) (words : List ℕ) : Array A :=
  ((words.flatMap (fun x => (List.range step).map (fun i => get ((x >>> (bits*i)) % (2^bits))))).take size).toArray
def readLayout := unpackTable 1017 32 256 fromSlot
def readLines := unpackTable 1017 640 24 fromWord

open Lean Elab Term L128.Fiber.Reader L128.Bound23.Lanes in
def literalBlocks (file : String) (stride size : Nat) (c : Name) : TermElabM Expr := do
  let bytes ← IO.FS.readBinFile file
  unless bytes.size == size do throwError "Unexpected table size"
  let mut pieces := #[]
  for j in [:(size+stride-1)/stride] do
    let x := wordAt bytes (j*stride) (min stride (size-j*stride)) 18
    pieces := pieces.push (mkRawNatLit x)
  return mkApp (mkConst c) (listOf ``Nat pieces)

elab "layoutData% " f:str : term => literalBlocks f.getString 1024 (1017*4) ``readLayout
elab "momentData% " f:str : term => literalBlocks f.getString 1920 (1017*80) ``readLines

def Vec.same (a b : Vec ℤ) := (a.e == b.e) && (a.d == b.d) && (a.p == b.p) && (a.w == b.w)
  && (a.t == b.t) && (a.m == b.m) && (a.l == b.l) && (a.r == b.r)
theorem Vec.extended {a b : Vec ℤ} (h : a.same b = true) : a = b := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_⟩ := b
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  simp only [h.1.1.1.1.1.1.1,h.1.1.1.1.1.1.2,h.1.1.1.1.1.2,h.1.1.1.1.2,
    h.1.1.1.2,h.1.1.2,h.1.2,h.2]

def Location.ok (r : Location) : Bool :=
  let f := table r.id
  decide (r.address < 45 ∧ arity r.address = f.roots ∧ key r.address = head (edge f.edges) f.roots) &&
    pass (edge f.edges) f.roots

def verify (t : Layout) (m : Lines) (b : Tray) : Bool :=
  each 1017 fun i =>
    let r := lookup t i
    Vec.same (fetch m i) (statistics (table r.id) r.mark (b[r.address]?.getD []))

abbrev Records := ℕ → Lines
def certification (l u : ℕ) (s : Sheet) (t : Layout) (ms : Records) : Bool :=
  each (u-l) fun i => verify t (ms (l+i)) (s (l+i))

def Statistics (l u : ℕ) (t : Layout) (ms : Records) : Prop :=
  ∀ i, l ≤ i → i < u → ∀ j < 1017,
   let r := lookup t j
   let f := table r.id
   pass (edge f.edges) f.roots = true ∧
   ∀ a : Point, a.root = r.mark →
    (fetch (ms i) j).atReal (coefficients f.g a) =
      4*(f.g:ℝ)^2 * ((contents f i).map (fun x => charge f x a)).sum

theorem certify {l u : ℕ} {s : Sheet} {t : Layout} {ms : Records}
    (hs : Proof l u s) (ht : each 1017 (fun j => (lookup t j).ok) = true)
    (h : certification l u s t ms = true) : Statistics l u t ms := by
  intro i hi hu j hj
  let r := lookup t j
  let f := table r.id
  have hh := each_iff.mp h (i-l) (by omega)
  rw [Nat.add_sub_of_le hi] at hh
  have he : fetch (ms i) j = statistics f r.mark ((s i)[r.address]?.getD []) :=
    Vec.extended (each_iff.mp hh j hj)
  have hc : r.ok = true := each_iff.mp ht j hj
  simp only [Location.ok,Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨hc.2, fun a ha => ?_⟩
  have hf : Respects f.roots (book8.get i) (pattern f) ((s i)[r.address]?.getD []) := by
    have H := hs i hi hu _ hc.1.1
    rw [hc.1.2.1,hc.1.2.2] at H
    exact H
  rw [he,← ha]
  exact integral (table_ok r.id).1 hf a

theorem combined {l m u : ℕ} {s v : Records} {t : Layout}
    (a : Statistics l m t s) (h : Statistics m u t v) :
    Statistics l u t (combine m s v) := by
  intro i hi hu j hj
  dsimp only [combine]
  split_ifs with h₁
  · exact a i hi h₁ _ hj
  · exact h i (by omega) hu _ hj

end L128.Bound23.Price
#print axioms L128.Bound23.Price.certify
