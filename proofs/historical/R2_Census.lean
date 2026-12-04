import R2_Replay
namespace R2Census
open SpectralReplay
inductive Primal where
  | cut (side : Nat)
  | gram (s : Nat) (rows : Array (Array Int))
def dot (a b : Array Int) := (List.range a.size).foldl (fun u j => u+a[j]!*b[j]!) 0
/-- Each row of the Gram trial is completed with its own orthogonal square-root slack. -/
def bound (g : Graph) (p : Primal) : Bool := Id.run do
  if !g.valid then return false
  let n := g.units.size
  let N := Int.ofNat g.units.toList.sum
  if let .gram scale v := p then
    if scale==0 || v.size != n || !(v.all (fun a => a.size == v[0]!.size && dot a a≤(Int.ofNat scale)^2)) then
      return false
  let (s,cost) : Int × (Nat → Nat → Int) := match p with
    | .cut b => (1, fun i j => if b.testBit i==b.testBit j then 2 else 0)
    | .gram scale v => ((Int.ofNat scale)^2, fun i j => (Int.ofNat scale)^2+dot v[i]! v[j]!)
  let mut val : Int := 0
  for i in List.range n do
    for j in List.range i do
      if g.adj i j then val := val+Int.ofNat (g.units[i]!*g.units[j]!)*cost i j
  return 100*val≤7*N*N*s
end R2Census
