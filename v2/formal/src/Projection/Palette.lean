import Projection.Paint

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Palette where
  labels : Finder
  cache : Array ℕ

def hint (n : ℕ) (p : Palette) (h m : ℕ) := p.cache[h*2^n+m]?.getD 0

def raw (n : ℕ) (T : Book) (p : Palette) (h m : ℕ) :=
  p.labels.code (coloured n (edge (T.get h)) m.testBit)

/-- On a miss use the defining formula. Out-of-palette masks never create an
assumption about the graph or its weights. -/
def tone (n : ℕ) (T : Book) (p : Palette) (h m : ℕ) :=
  let v:=hint n p h m
  if m < 2^n ∧ v≠0 then v-1 else raw n T p h m

def cached (n : ℕ) (T : Book) (p : Palette) (l u : ℕ) : Bool :=
  each (u-l) fun i=>each (2^n) fun m=>
    let v:=hint n p (l+i) m
    v==0 || v-1==raw n T p (l+i) m

def Colours (n : ℕ) (T : Book) (p : Palette) (l u : ℕ) : Prop :=
  ∀ i,l≤i→i<u→∀ m,tone n T p i m=raw n T p i m

variable {n l a b : ℕ} {T : Book} {p : Palette}
theorem cache_ok (h : cached n T p l b=true) : Colours n T p l b := by
  intro i hl hu m
  unfold tone
  dsimp only
  split_ifs with hs
  · have hh:=each_iff.mp (each_iff.mp h (i-l) (by omega)) m hs.1
    simp only [Nat.add_sub_of_le hl,Bool.or_eq_true,beq_iff_eq] at hh
    exact hh.resolve_left hs.2
  · rfl

theorem Colours.join (h : Colours n T p l a) (k : Colours n T p a b) :
    Colours n T p l b := by
  intro i hl hu
  rcases lt_or_ge i a with he|he
  · exact h i hl he
  · exact k i he hu

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.cache_ok
#print axioms L128.Bound23.Price.Projection.Colours.join
