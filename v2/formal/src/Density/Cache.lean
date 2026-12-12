import Density.Band
import Balance.Gram.Positive

/-! Only successful reads count. Both address arrays and both canonical signatures are checked before using a cached cost. Signed values are proved from their policies. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


open L128.Host

structure Lane where
  tiles : Array Tile
  back : Array ℕ

def Lane.row (l : Lane) (i : ℕ) := l.tiles.getD i .empty

def Lane.pick (l : Lane) (t : Tile) : Option ℕ :=
  let c:=t.canon
  let i:=l.back.getD c.index l.tiles.size
  if i<l.tiles.size ∧ l.row i=c then some i else none

theorem Lane.sound {l : Lane} {t : Tile} {i : ℕ} (h : l.pick t=some i) :
    i<l.tiles.size ∧ l.row i=t.canon := by
  simp only [pick] at h
  split at h
  · have he:=Option.some.inj h
    subst i
    assumption
  · contradiction

structure Seal where
  key : ℕ
  band : Band
  head : Lane
  tail : Lane
  costs : Array ℤ

def Seal.cell (s : Seal) (i j : ℕ) := s.costs.getD (i*s.tail.tiles.size+j) 0

def Seal.covers (s : Seal) (six : Bool) (start n : ℕ) : Bool :=
  each n fun k=>each s.tail.tiles.size fun j=>
    s.cell (start+k) j == s.band.total six (s.head.row (start+k)) (s.tail.row j)

def Seal.Cover (s : Seal) (six : Bool) (start n : ℕ) : Prop :=
  ∀ k, k<n → ∀ j, j<s.tail.tiles.size →
    s.cell (start+k) j=s.band.total six (s.head.row (start+k)) (s.tail.row j)

theorem Seal.cover {s : Seal} {six : Bool} {start n : ℕ}
    (h : s.covers six start n=true) : s.Cover six start n := by
  simpa only [covers,each_iff,beq_iff_eq,Cover] using h

theorem Seal.Cover.join {s : Seal} {six : Bool} {a m n : ℕ}
    (l : s.Cover six a m) (r : s.Cover six (a+m) n) :
    s.Cover six a (m+n) := by
  intro k hk j hj
  by_cases h : k<m
  · exact l k h j hj
  · have e : a+k=a+m+(k-m) := by omega
    rw [e]
    exact r _ (by omega) _ hj

def Seal.Good (s : Seal) (six : Bool) : Prop :=
  s.band.valid=true ∧ s.Cover six 0 s.head.tiles.size

def Seal.fetch (s : Seal) (a c : Tile) : Option ℤ := do
  let i ← s.head.pick a
  let j ← s.tail.pick c
  return s.cell i j

theorem Seal.fetch_sound {s : Seal} {six : Bool} (h : s.Good six)
    {a c : Tile} {z : ℤ} (hz : s.fetch a c=some z) : z=s.band.total six a c := by
  cases h₁ : s.head.pick a with
  | none => simp [fetch,h₁] at hz
  | some i =>
    cases h₂ : s.tail.pick c with
    | none => simp [fetch,h₁,h₂] at hz
    | some j =>
      simp only [fetch,h₁,h₂,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at hz
      have ha:=Lane.sound h₁
      have hc:=Lane.sound h₂
      have hh:=h.2 i ha.1 j hc.1
      rw [zero_add,ha.2,hc.2,Band.canon] at hh
      exact hz.symm.trans hh

end L128.Density
#print axioms L128.Density.Seal.fetch_sound
#print axioms L128.Density.Seal.Cover.join
