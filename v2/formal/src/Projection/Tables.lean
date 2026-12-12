import Projection.Menus

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


namespace Hinge

structure Menu where
  orders : List OptionField
  codes : Array ℕ
  index : Array ℕ
  start : ℕ

def same (a b : Blend) := (a.x==b.x) && (a.y==b.y) && (a.z==b.z)

theorem same_eq {a b : Blend} (h : same a b=true) : a=b := by
  cases a;cases b
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩:=h
  rfl

namespace Menu
def empty : Menu := ⟨[],#[],#[],0⟩
def code (m : Menu) (i : ℕ) := m.codes[i]?.getD 0
def id (m : Menu) (x : ℕ) := m.index[x]?.getD m.codes.size
def present (m : Menu) (x : ℕ) :=
  decide (m.id x<m.codes.size) && (m.code (m.id x)==x)

def address (m : Menu) (i j : ℕ) (e : Bool) := m.start+i*(i+1)+2*j+e.toNat
def cell (m : Menu) (a : Array Blend) (i j : ℕ) (e : Bool) :=
  a[m.address i j e]?.getD Blend.zero

def check (m : Menu) (a : Array Blend) (first : Bool) :=
  each m.codes.size fun i=>each (i+1) fun j=>
    let f:=chargeList first m.orders (m.code i) (m.code j)
    same (m.cell a i j false) (f false) && same (m.cell a i j true) (f true)

def fast (m : Menu) (a : Array Blend) (first : Bool) : Rule := fun x y e=>
  if m.present x && m.present y then
    let i:=m.id x
    let j:=m.id y
    if j ≤ i then m.cell a i j e else m.cell a j i e
  else chargeList first m.orders x y e

variable {m : Menu} {a : Array Blend} {first : Bool}
theorem at_pair (h : m.check a first=true) {i j : ℕ} (hi : i<m.codes.size)
    (hj : j ≤ i) (e : Bool) :
    m.cell a i j e=chargeList first m.orders (m.code i) (m.code j) e := by
  have he:=each_iff.mp (each_iff.mp h i hi) j (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true] at he
  cases e
  · exact same_eq he.1
  · exact same_eq he.2

theorem fast_eq (h : m.check a first=true) (x y : ℕ) (e : Bool) :
    m.fast a first x y e=chargeList first m.orders x y e := by
  simp only [fast]
  split_ifs with hxy hx
  · simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hxy
    rw [at_pair h hxy.1.1 hx,hxy.1.2,hxy.2.2]
  · simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hxy
    rw [at_pair h hxy.2.1 (le_of_not_ge hx),hxy.1.2,hxy.2.2,ordered]
  · rfl
end Menu
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.same_eq
#print axioms L128.Bound23.Price.Projection.Hinge.Menu.at_pair
#print axioms L128.Bound23.Price.Projection.Hinge.Menu.fast_eq
