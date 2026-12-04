import R4_H1Replay
open SpectralReplay R2Replay
namespace R4
def iterCheck (d : Data) (corrected s1 s2 : Bool) (p1 : Proposal) (i1 : Nat)
    (p2 : Proposal) (i2 : Nat) (ps : List Proposal) (num den : Nat) : Bool := Id.run do
  let g:=d.graph
  let deg:=degrees g
  let L:=spread d deg
  if !admissible d deg || !maximal g then return false
  let mut st:=initial g
  for (p,s,i) in [(p1,s1,i1),(p2,s2,i2)] do
    let some (h,flat):=direction g st 4 p | return false
    if flat then return false
    let some v:=endpoint g st (if s then h else h.map Box.neg) i | return false
    st:=v
  let mut centre:=false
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
  return den>0 && (50*num>den) && e*den==4*g.units.toList.sum^2*num
end R4

#print axioms R4.iterCheck
