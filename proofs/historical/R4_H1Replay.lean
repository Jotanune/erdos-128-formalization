import R4_RawMode
namespace R4
open SpectralReplay R2Replay
/-- Reach both parities at every core vertex. The zero signless form forces
opposite values on adjacent vertices, hence the whole core vanishes. -/
def soleEdgeKernel (g : Graph) : Bool := Id.run do
  let n:=g.units.size
  if n<3 then return false
  let m:=n-2
  if !(g.units[m]! == g.units[m+1]! && g.rows[m]! == 1 <<< (m+1) && g.rows[m+1]! == 1 <<< m) then return false
  let mut even := 1
  let mut odd := 0
  for _ in List.range (2*m) do
    let join := fun (mask : Nat) => (List.range m).foldl (fun b i => if mask.testBit i then b ||| g.rows[i]! else b) 0
    let a:=even ||| join odd
    odd:=odd ||| join even
    even:=a
  return even == (1 <<< m)-1 && odd == even
def maximal (g : Graph) := (List.range g.units.size).all fun i =>
  (List.range i).all fun j => g.adj i j || g.rows[i]! &&& g.rows[j]! != 0

def leafNumer (g : Graph) (st : State) (corrected : Bool) : Option Nat := do
  guard (st.active.size==1)
  let N:=g.units.toList.sum
  let x := (List.range g.units.size).toArray.map (fun i=>if st.high[i]! then 2*g.units[i]! else 0)
  let a:=st.active[0]!
  guard (x.toList.sum≤N && N-x.toList.sum≤2*g.units[a]!)
  let v:=x.set! a (N-x.toList.sum)
  let u:=energyNumer g v
  if !corrected then return u
  return min u (energyNumer g (makeVNat g v))
where makeVNat (g : Graph) (v : Array Nat) := (List.range g.units.size).toArray.map (fun i=>2*g.units[i]!-v[i]!)

def checkH1 (d : Data) (dis corrected plus : Bool) (start : Proposal) (hit : Nat)
    (ps : List Proposal) (num den : Nat) (requireFailure : Bool := true) : Bool := Id.run do
  let g:=d.graph
  let deg:=degrees g
  let L:=spread d deg
  if !admissible d deg then return false
  let mut st:=initial g
  if dis then
    if !soleEdgeKernel g then return false
    let a:=g.units.size-2
    let b:=a+1
    st:=⟨(st.f.set! a (if plus then get g.W a else z)).set! b (if plus then z else get g.W b),
         (List.range a).toArray,(st.high.set! a plus).set! b (!plus)⟩
  else
    if !maximal g then return false
    let some (h,_) := direction g st 4 start | return false
    let some v := endpoint g st (if plus then h else h.map Box.neg) hit | return false
    st:=v
  let mut centre:=dis
  for p in ps do
    if corrected then
      let some h:= dir d deg L st.active p | return false
      let some a:=endpoint g st h p.plus | return false
      let some b:=endpoint g st (h.map Box.neg) p.minus | return false
      let va:=val d deg L a.f
      let vb:=val d deg L b.f
      if !centre && !(if p.choosePlus then va.hi<vb.lo else vb.hi<va.lo) then return false
      st:=if p.choosePlus then a else b
    else
      let some next:=advance g st 1 p | return false
      st:=next
    centre:=false
  let some e:=leafNumer g st corrected | return false
  return den>0 && (!requireFailure || 50*num>den) && e*den==4*g.units.toList.sum^2*num
end R4

#print axioms R4.checkH1
