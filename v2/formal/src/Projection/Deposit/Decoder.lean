import Projection.Deposit.Bill
import Projection.Ink

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

/-- Small integers and rational numerators are decoded as data. All checks on
the resulting payment, including its projected prices, are performed separately. -/
def stamp (i g : ℕ) (xs : Array ℕ) : Fork.Stamp := Id.run do
  let mut v := Array.replicate 512 0
  let mut labels := #[]
  for x in xs do
    let a := x%16
    let b := x/16%16
    let e := x/256==1
    v := v.setIfInBounds x labels.size
    v := v.setIfInBounds (b+16*a+256*e.toNat) labels.size
    labels := labels.push (Fork.Label.mk a b e)
  return ⟨i,g,labels.size,labels,v⟩
def digits (n : ℕ) : Mon :=
  ((List.range 4).map fun i=>n/32^i%32).filterMap fun v=>if v=0 then none else some (v-1)
def bases (a : Array ℕ) (i : ℕ) : ℕ→List ℕ→List Basis
| _,[] => []
| j,n::ns => ((List.range n).map fun k=>(j+k,digits (a[i+j+k]?.getD 0)))::bases a i (j+n) ns

structure Slip where
  symbol : ℕ
  height : ℕ
  fields : List ℕ
def payments (a : Array ℕ) (d : Array ℤ) : ℕ→ℕ→List Slip→List Payment
| _,_,[] => []
| i,j,p::xs =>
  let n:=p.fields.sum
  let r:=(List.range p.height).map fun k=>d.extract (j+n*k) (j+n*(k+1))
  ⟨p.symbol,(bases a i 0 p.fields).toArray,r⟩::payments a d (i+n) (j+n*p.height) xs
def book (g : Guards) (l : List Slip) (a : Array ℕ) (d : Array ℤ) :=
  Block.mk g (payments a d 0 0 l)
def coefficients (a : Array ℕ) (d : Array ℤ) (q : ℕ) : List Witness :=
  (List.range a.size).map fun i=>
    ⟨digits (a[i]?.getD 0),((d[2*i]?.getD 0:ℤ):ℚ)/q,((d[2*i+1]?.getD 0:ℤ):ℚ)/q⟩

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.coefficients
#print axioms L128.Bound23.Price.Projection.Deposit.payments
