import Density.Round
import Tariff.Rates

/-! Exact common denominators per policy. The finite tariff index is checked against its reconstructed rational tuple. Unused signature masks carry zero. -/
namespace L128.Density
open Erdos128 Finset L128.Tariff
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192


structure Price where
  id : ℕ
  D : ℕ
  a : ℤ
  k : ℤ
  L : ℤ
  c : ℤ

def Price.rate (b : Price) : Rate :=
  ⟨(b.a:ℚ)/b.D,(b.k:ℚ)/b.D,(b.L:ℚ)/b.D,(b.c:ℚ)/b.D⟩

def Price.valid (b : Price) : Bool := decide (0 < b.D ∧ rates[b.id]? = some b.rate)

theorem Price.accepted {b : Price} (h : b.valid = true) : 0 < b.D ∧ b.rate ∈ rates := by
  simp only [valid,decide_eq_true_eq] at h
  exact ⟨h.1,List.mem_of_getElem? h.2⟩

structure Cell where
  x : ℤ
  v : ℤ
  q : ℤ
  p : ℤ

def Cell.nil : Cell := ⟨0,0,0,0⟩
def Cell.ok (i : Cell) : Bool := decide (|i.x|+|i.v| ≤ 96)
noncomputable def Cell.occ (i : Cell) : ℝ := (i.x:ℝ)/96
noncomputable def Cell.step (i : Cell) : ℝ := (i.v:ℝ)/96

structure Policy where
  price : Price
  atMask : Array Cell
  a : ℤ
  d : ℕ
  scale : Scale

def Policy.read (b : Policy) (i : ℕ) := b.atMask.getD i .nil

def Policy.valid (b : Policy) : Bool :=
  b.price.valid && b.atMask.all Cell.ok && decide (0<b.d ∧ 0 < b.scale.n)

theorem Policy.conditions {b : Policy} (h : b.valid = true) :
    (0 < b.price.D ∧ b.price.rate ∈ rates) ∧ (0<b.d ∧ 0 < b.scale.n) ∧
    ∀ i, |(b.read i).occ|+|(b.read i).step| ≤ 1 := by
  simp only [valid,Bool.and_eq_true,Array.all_eq_true,decide_eq_true_eq] at h
  refine ⟨Price.accepted h.1.1,h.2,?_⟩
  intro i
  have H : (b.read i).ok = true := by
    rw [read,Array.getD_eq_getD_getElem?]
    by_cases hlt : i < b.atMask.size
    · simpa only [Array.getElem?_eq_getElem hlt,Option.getD_some] using h.1.2 i hlt
    · rw [Array.getElem?_eq_none (le_of_not_gt hlt)]
      exact (by decide : Cell.nil.ok=true)
  have HI := of_decide_eq_true H
  simp only [Cell.occ,Cell.step,abs_div,abs_of_pos (by norm_num : (0:ℝ)<96),←add_div]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<96),one_mul]
  exact_mod_cast HI

def bit (e : Bool) : ℤ := if e then 1 else 0

def Price.B (r : Price) (e : Bool) (x y : Cell) : ℤ :=
  let v:=bit e
  v*r.D*96*96-4*r.c*96*96+192*(r.L*v-r.k)*(x.x+y.x)+(v*r.D+4*r.a)*x.x*y.x

def Price.C (r : Price) (e : Bool) (x y : Cell) : ℤ :=
  let v:=bit e
  192*(r.L*v-r.k)*(x.v+y.v)+(v*r.D+4*r.a)*(x.v*y.x+x.x*y.v)

def Price.H (r : Price) (e : Bool) (x y : Cell) : ℤ :=
  bit e*r.D*max 0 (x.v*y.v)+4*max 0 r.a*x.v*y.v

def Policy.six (b : Policy) (e : Bool) (i j : ℕ) : ℤ :=
  b.price.B e (b.read i) (b.read j)

def Policy.four (b : Policy) (e : Bool) (i j k l : ℕ) : ℤ :=
  let x:=b.read i
  let y:=b.read j
  let m:=b.read k
  let n:=b.read l
  let a:=b.a
  let d:ℤ:=b.d
  let z:=m.q*n.q
  let u:=m.p*n.p
  b.price.B e x y*(d*d*(z+u)) + b.price.C e x y*(d*d*(m.q*n.p+m.p*n.q)) +
    b.price.H e x y*(4*(a*a*z+(d-a)*(d-a)*u))

end L128.Density
#print axioms L128.Density.Price.accepted
#print axioms L128.Density.Policy.conditions
