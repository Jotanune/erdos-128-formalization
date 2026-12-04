import R4_H1Replay
open SpectralReplay R2Replay
namespace R4
def positive (M : Mat) : Bool := Id.run do
  let mut H:=M
  for i in List.range H.size do
    let d:=atM H i i
    if d.lo≤0 then return false
    for j in List.range' (i+1) (H.size-i-1) do
      let c:=(atM H j i).div d
      let mut v:=H[j]!
      for k in List.range' (i+1) (H.size-i-1) do
        v:=v.set! k ((get v k).sub (c.mul (atM H i k)))
      H:=H.set! j v
  return true

/-- h is in mass coordinates. Certify the uncentered weighted L² mass in
the lobe and separate q(full) from q(core) by the one-site apex test. -/
def localized (g : Graph) (p : Proposal) (n : Nat) : Bool := Id.run do
  if !g.valid || !maximal g || n≥g.units.size then return false
  let some (h,_) := rawDirection g (initial g) 4 p | return false
  let w:=g.W
  let q:=makeV h.size fun i=>((get h i).mul (get h i)).div (get w i)
  let core:=sumV (q.extract 0 n)
  let total:=sumV q
  if total.lo≤0 || 1000000*core.hi≥total.lo then return false
  let N:=g.units.toList.sum
  let apex:=g.units.size-1
  if 100*(degrees g)[apex]!≥N then return false
  let m:=(g.units.extract 0 n).toList.sum
  let deg:=fun i=>((List.range n).map fun j=>if g.adj i j then g.units[j]! else 0).sum
  let K:=makeM n fun i j=>if i==j then Box.ratio (100*(deg i:Int)-m) (100*g.units[i]!)
                          else if g.adj i j then one else z
  return positive K
end R4

#print axioms R4.localized
