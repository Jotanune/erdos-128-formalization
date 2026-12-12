import Projection.Probe

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


structure Atlas where
  symbols : Array Packet
  stride : ℕ
  seats : Array ℕ

def packetOf (x : ℕ) : Packet :=
  ⟨x%1024,(x >>> 10)%8192,(x >>> 23)%8192,x.testBit 36⟩
def rotationOf (x : ℕ) : Rotation :=
  ⟨x%2^64,(x >>> 64)%2^64,(x >>> 128)%2^64⟩

def Atlas.pin (a : Atlas) (i j : ℕ) :=
  (a.seats[a.stride*i+j/16]?.getD 0 >>> (20*(j%16)))%1048576
def Atlas.atom (a : Atlas) (k : ℕ) :=
  a.symbols[k]?.getD (packetOf 0)
def turn (s : Array Rotation) (i : ℕ) :=
  s[i]?.getD (rotationOf 0)
def rotations (r m : ℕ) (s : Array Rotation) :=
  each s.size fun k=>(turn s k).valid r m

variable {r m : ℕ}

def survey (u : Context r m) (b : Family) (ds : List ℕ) (a : Atlas) (s : Array Rotation)
    (l t : ℕ) (z : Array ℕ) :=
  let keys:=ds.toArray
  each (t-l) fun d=>let i:=l+d; let g:=graph b i
                    each ds.length fun j=>let k:=a.pin i j; let h:=z[d*ds.length+j]?.getD 0
                      decide (k<a.symbols.size) && decide (h<s.size) &&
                        probe r m u.T g (keys[j]?.getD 0) (turn s h) (a.atom k)

def Confirmed (u : Context r m) (b : Family) (ds : List ℕ) (a : Atlas) (s : Array Rotation)
    (l t : ℕ) :=
  ∀ i,l≤i→i<t→∀ j < ds.length,
    a.pin i j < a.symbols.size ∧
    ∃ h<s.size,probe r m u.T (graph b i) (ds[j]?.getD 0)
      (turn s h) (a.atom (a.pin i j))=true

variable {u : Context r m} {b : Family} {ds : List ℕ}
    {a : Atlas} {s : Array Rotation} {l t j : ℕ} {z : Array ℕ}

theorem seen (h : survey u b ds a s l t z=true) : Confirmed u b ds a s l t := by
  intro i hl hu k hk
  have he:=each_iff.mp (each_iff.mp h (i-l) (by omega)) k hk
  simp only [Nat.add_sub_of_le hl,Bool.and_eq_true,decide_eq_true_eq,List.getElem?_toArray] at he
  exact ⟨he.1.1,_,he.1.2,he.2⟩

theorem Confirmed.append (h : Confirmed u b ds a s l j) (f : Confirmed u b ds a s j t) :
    Confirmed u b ds a s l t := by
  intro i hl hu
  rcases lt_or_ge i j with he|he
  · exact h i hl he
  · exact f i he hu

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.seen
#print axioms L128.Bound23.Price.Projection.Confirmed.append
