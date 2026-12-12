import Projection.Range
import Projection.Weights

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes

def upperSlot (k : ℕ) :=
  if k<6 then (2+k/2,k%2) else ((k-8)/2,(k-8)%2)

def fixedSlot (s : Slab) (i : ℕ) :=
  if s.support.key="Lower" then ((i-3231)/3,(i-3231)%3)
  else if s.support.key="West" then ((i-2999)/3,(i-2999)%3)
  else if s.support.key="UpperA" then upperSlot (i-1765)
  else upperSlot (i-1441)

def fixedTest (a : List Small) (s : Slab) (x : Lanes.Term) :=
  let q:=fixedSlot s x.ident
  match a[q.1]? with
  | none=>false
  | some k=>column s x q.2 k

def checks (m : Mechanism) (f : Slab→Lanes.Term→Bool) :=
  programs.all fun p=>(p.rows.filter (tagged m p.slab)).all (f p.slab)

theorem extracted {m : Mechanism} {f : Slab→Lanes.Term→Bool} (h : checks m f=true)
    {p : Program} (hp : p∈programs) {x : Lanes.Term}
    (hx : x ∈ p.rows.filter (tagged m p.slab)) : f p.slab x=true :=
  List.all_eq_true.mp (List.all_eq_true.mp h p hp) x hx

theorem fixed_paid {a : List Small}
    (h : checks .fixed (fixedTest a)=true)
    (hu : ∀ {k},k∈a → ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V→ℝ}
      (tf : TriangleFree G) (_hw : Normalized w),
      0 ≤ expect tf w start8 (fun i=>(Small.vector k i:ℝ)))
    {p : Program} (hp : p∈programs) : Paid.{u} p.slab (p.rows.filter (tagged .fixed p.slab)) := by
  intro V _ G w tf hw _ hr x hx
  have he:=extracted h hp hx
  unfold fixedTest at he
  dsimp only at he
  cases hk : a[(fixedSlot p.slab x.ident).1]? with
  | none=>rw [hk] at he; contradiction
  | some k=>
    rw [hk] at he
    exact column_paid tf hw hr he (hu (List.mem_of_getElem? hk) tf hw)

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.extracted
#print axioms L128.Bound23.Price.Projection.fixed_paid
