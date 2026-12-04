import R4_RawMode
namespace R4
open SpectralReplay R2Replay
def clipB (x : Box) : Box := ⟨max (-unitScale) (min unitScale x.lo),max (-unitScale) (min unitScale x.hi)⟩
def absB (x : Box) : Box := ⟨max 0 (max x.lo (-x.hi)),x.mag⟩
def cell (g : Graph) (v : Vec) (l h : Int) : Bool := Id.run do
  let t : Box := ⟨l,h⟩
  let w:=g.W
  let u:=v.map fun a => clipB (t.mul a)
  let d:=makeV u.size fun i => (get w i).mul (get u i)
  let m:=absB (sumV d)
  let e:=g.E w
  let num:=((e.add (g.E d)).mul (Box.whole 2)).add (((Box.whole 4).mul e).mul m)
  let den:=((one.add m).mul (one.add m)).mul (Box.whole 8)
  return 164738000*num.lo>4306971*den.hi
def cover (g : Graph) (v : Vec) (l h : Int) : Nat → Bool
  | 0 => cell g v l h
  | k+1 => cell g v l h || (cover g v l ((l+h)/2) k && cover g v ((l+h)/2) h k)
def shore (g : Graph) (S B R : List Nat) (attain : Bool := false) : Bool := Id.run do
  let mass := fun (J : List Nat) => (J.map fun i => g.units[i]!).sum
  let dr := fun i => mass (R.filter (fun j => g.adj i j))
  let s:=mass S; let b:=mass B; let N:=g.units.toList.sum
  if 2*b<s then return !attain
  if b==0 then return false
  let e:=(B.map fun i => g.units[i]!*mass (B.filter fun j => i<j && g.adj i j)).sum
  let c:=(B.map fun i => g.units[i]!*dr i).sum
  -- A weighted median is attained at a support degree (zero for empty R).
  let prices:=0::R.map dr
  let charge := fun (d : Nat) =>
    let spread:=(R.map fun i => g.units[i]!*(max (dr i) d-min (dr i) d)).sum
    (2000*s*s*e+49*4*b*b*(N-s)^2+2000*b*b*spread+2000*s*b*c)*164738000
  let rhs:=4306971*2000*4*b*b*N*N
  let full := (2000*s*s*e+49*4*b*b*(N-s)^2+4000*s*b*c)*164738000
  if full<rhs then return false
  return if attain then prices.any (fun d=>charge d==rhs) else prices.all (fun d=>charge d≥rhs)
def repaired (d : Data) (p : Proposal) (ord : List Nat) (x : Array Nat) (num den : Nat) : Bool := Id.run do
  let g:=d.graph; let n:=g.units.size; let N:=g.units.toList.sum
  if !g.valid || !maximalTF g then return false
  let D:=degrees g
  let rho:=((List.range n).map fun i=>g.units[i]!*D[i]!).sum
  if !(D.all fun a => 2000*a≥196*N && 2500*a≤919*N) || !(2486*N*N≤10000*rho && 10000*rho≤3197*N*N) then return false
  let some (h,_) := rawDirection g (initial g) 4 p | return false
  if 50*p.alpha>7*unitScale then return false
  let v:=makeV n fun i => (get h i).div (get g.W i)
  if !(v.all fun a => (absB a).lo*8>unitScale) then return false
  if ord.mergeSort != List.range n then return false
  let twins := fun (i j : Nat) => g.rows[i]! == g.rows[j]! && g.units[i]! == g.units[j]! && ((get v i).lo>0)==((get v j).lo>0)
  for i in List.range (n-1) do
    if (absB (get v ord[i]!)).lo≤(absB (get v ord[i+1]!)).hi && !twins ord[i]! ord[i+1]! then return false
  if !cover g v 0 (8*unitScale) 20 then return false
  let mut attained:=false
  for k in List.range n do
    if k+1<n && twins ord[k]! ord[k+1]! then continue
    let S:=ord.take (k+1); let R:=ord.drop (k+1)
    if !shore g S (S.filter fun i => (get v i).lo>0) R || !shore g S (S.filter fun i => (get v i).hi<0) R then return false
    attained:=attained || shore g S (S.filter fun i => (get v i).lo>0) R true || shore g S (S.filter fun i => (get v i).hi<0) R true
  return attained && 2000*4306971>49*164738000 && x.size==n && x.toList.sum==N && ((List.range n).all fun i=>x[i]!≤2*g.units[i]!) &&
    ((ord.takeWhile (fun i => twins i ord[0]!)).all (fun i=>x[i]! == 2*g.units[i]!)) && energyNumer g x*den==num*4*N*N && 125*num<3*den && den>0
where maximalTF (g : Graph) := (List.range g.units.size).all fun i =>
        (List.range i).all fun j => g.adj i j || g.rows[i]! &&& g.rows[j]! != 0
end R4

#print axioms R4.repaired
