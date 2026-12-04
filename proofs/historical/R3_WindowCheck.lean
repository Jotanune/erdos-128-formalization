import R3_VariationalBarrier
namespace R3Window
open SpectralReplay
inductive Cert where
  | mode (u : Array Int)
  | shore (sites side : Nat) (half : Bool)
def check (g : Graph) (cert : Cert) : Bool := Id.run do
  if !g.valid then return false
  let ns := List.range g.units.size
  let N := g.units.toList.sum
  let mut edges := 0
  for i in ns do
    for j in ns do
      if i<j && g.adj i j then edges := edges+g.units[i]!*g.units[j]!
  if !(2486*N*N≤20000*edges && 20000*edges≤3197*N*N) then return false
  match cert with
  | .mode u =>
    let S : Int := 100000000
    if u.size != g.units.size || !u.all (fun v => -S≤v && v≤S) then return false
    let m : Int := Int.ofNat (Int.natAbs ((ns.map (fun i => Int.ofNat g.units[i]!*u[i]!)).sum : Int))
    let L : Int := Int.ofNat N*S
    let mut ez : Int := 0
    for i in ns do
      for j in ns do
        if i<j && g.adj i j then ez := ez+(g.units[i]!:Int)*g.units[j]!*u[i]!*u[j]!
    return 125*(2*((edges:Int)*S*S+ez)*N+4*(edges:Int)*m*S) < 24*(L+m)*(L+m)*N
  | .shore mask side half =>
    let S := ns.filter (fun i => mask.testBit i)
    let B := ns.filter (fun i => side.testBit i)
    let R := ns.filter (fun i => !(mask.testBit i))
    let s := (S.map fun i => g.units[i]!).sum
    let b := (B.map fun i => g.units[i]!).sum
    if b==0 || 2*b<s || !(B.all fun i => mask.testBit i) then return false
    let e := (B.map fun i => ((B.filter fun j => i<j && g.adj i j).map fun j => g.units[i]!*g.units[j]!).sum).sum
    let c := (B.map fun i => ((R.filter fun j => g.adj i j).map fun j => g.units[i]!*g.units[j]!).sum).sum
    if half then
      let d := fun i => ((R.filter fun j => g.adj i j).map fun j => g.units[j]!).sum
      if !(R.all fun i => R.all fun j => d i==d j) then return false
    -- Twice the normalized residual coefficient, shore and (full or half) boundary,
    -- cleared over 2000 * 4 b² N².
    return 49*(N-s)*(N-s)*4*b*b+2000*s*s*e+(if half then 2000 else 4000)*s*b*c < 48*4*b*b*N*N
end R3Window
