import Projection.Tables
import Projection.Rates

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Curve.Reserve
namespace Hinge

structure Market where
  fixed : Bool
  terms : Array Menu
  rates : Array ℕ
  values : Array Blend

abbrev Portfolio := ℕ → Rule
def collect (p : Portfolio) (j : ℕ) : Tariff := fun h a b e=>
  let w:=p h a b e
  if j=0 then w.x else if j=1 then w.y else w.z
def interpolate (p : Portfolio) (t : ℝ) : Fee :=
  fun h a b e=>(p h a b e).eval t

namespace Market

def rate (p : Market) (h : ℕ) := p.rates[h]?.getD 0
def active (p : Market) (h : ℕ) := decide (h<p.terms.size ∧ 0<p.rate h)
def shop (p : Market) (h : ℕ) := p.terms[h]?.getD Menu.empty
def total (p : Market) : Portfolio := fun h a b e=>
  if p.active h then Blend.scalar (p.rate h) ((p.shop h).fast p.values p.fixed a b e)
  else Blend.zero
def check (p : Market) (r : ℕ) (I : Band) (l t : ℕ) :=
  each (t-l) fun d=>let i:=l+d; let m:=p.shop i
                    (m.orders.all fun f=>f.good r I) && m.check p.values p.fixed
def Sound (p : Market) (r : ℕ) (I : Band) (l t : ℕ) :=
  ∀ i,l ≤ i→i<t→((p.shop i).orders.all fun f=>f.good r I)=true ∧
    (p.shop i).check p.values p.fixed=true

variable {p : Market} {r j l t : ℕ} {I : Band}

theorem checked (h : p.check r I l t=true) : p.Sound r I l t := by
  intro i hl hu
  have he:=each_iff.mp h (i-l) (by omega)
  simp only [Nat.add_sub_of_le hl,Bool.and_eq_true] at he
  exact he

theorem Sound.append (h : p.Sound r I l j) (f : p.Sound r I j t) : p.Sound r I l t := by
  intro i hl hu
  rcases lt_or_ge i j with he|he
  · exact h i hl he
  · exact f i he hu

theorem quiet (p : Market) (k : ℕ) : silent p.active (collect p.total k) := by
  intro i hi a b e
  simp [collect,total,hi,Blend.zero]

theorem paid [Fintype V] (bcl : Selection.Partitions.{u}) (s : Scope G w)
    (h : p.Sound r I 0 p.terms.size) {z : ℝ} (ht : window I z (density G w))
    (hf : p.fixed=true→z=0) (T : Book) :
    Safe r 1 T G w (interpolate p.total z) := by
  apply unit_safe
  intro i x
  by_cases he:p.active i=true
  · have hh:=he
    simp only [active,decide_eq_true_eq] at hh
    obtain ⟨hok,heq⟩:=h i (Nat.zero_le _) hh.1
    have hu:=charge_positive bcl s x ht hf hok
    simp only [interpolate,total,he,↓reduceIte,Blend.scalar_eval,Menu.fast_eq heq,lawMean_smul]
    exact mul_nonneg (by positivity) hu
  · simp [interpolate,total,he,Blend.zero_eval,lawMean]
end Market
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.Market.checked
#print axioms L128.Bound23.Price.Projection.Hinge.Market.Sound.append
#print axioms L128.Bound23.Price.Projection.Hinge.Market.quiet
#print axioms L128.Bound23.Price.Projection.Hinge.Market.paid
