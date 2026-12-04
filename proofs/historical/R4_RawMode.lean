import R2_Replay
namespace R4
open SpectralReplay
def rawDirection (g : Graph) (st : State) (m : Nat) (p : Proposal) : Option (Vec × Bool) := do
  let U := st.active
  let n := U.size
  guard (n≥2 && 1≤m && m≤4)
  let A := makeM n fun i j => if g.adj U[i]! U[j]! then one else z
  if A.all (fun r => r.all (fun v => v == z)) then
    return (makeV n (fun i => if i==0 then one else if i==1 then one.neg else z),true)
  if n==2 && m != 4 then return (#[one,one.neg],false)
  let full := m==4
  let dim := if full then n else n-1
  guard (p.trial.size==dim && p.alpha>p.lam)
  let W := g.W
  let w := U.map fun i => get W i
  let D := A.map (fun r => dots r w)
  let eps := Box.ratio 1 (10^10)
  let d := makeV n fun j =>
    let x := get st.f U[j]!; let v := get w j; let a := get D j
    if m==2 then x.mul (v.sub x)
    else if m==3 then v.mul ⟨max eps.lo a.lo,max eps.hi a.hi⟩ else v
  guard (d.all (fun a => a.lo>0 && a.hi≤unitScale))
  let invD := d.map Box.inv
  let K := makeM dim fun i j =>
    let a := atM A i j
    if full then if i==j then a.add ((get D i).div (get w i)) else a
    else (a.sub (atM A (n-1) j)).sub (atM A i (n-1))
  let B := makeM dim fun i j =>
    (if i==j then get invD i else z).add (if full then z else get invD (n-1))
  guard (oneNegative (makeM dim fun i j => (atM K i j).sub ((Box.raw p.alpha).mul (atM B i j))))
  let v := p.trial.map Box.raw
  let v := if full then v else v.push (sumV v).neg
  let Av := A.map fun row => dots row v
  let center := if full then z else (dots d Av).div (sumV d)
  let F := makeV n fun i =>
    ((((get d i).mul ((get Av i).sub center)).add
      (if full then (get D i).mul (get v i) else z)).sub ((Box.raw p.lam).mul (get v i)))
  -- N bounds S² times the squared dual residual, retaining 640-bit products.
  let N := (List.range n).foldl (fun (t : Int) i =>
    let a := (get F i).mag
    t+Box.ceilRatio (a*a*unitScale) (get d i).lo) 0
  let root : Int := rootBound N 0 1024 11
  guard (N≥0 && root*root≥N)
  let err := Box.ceilRatio (root*unitScale) (p.alpha-p.lam)
  guard (v.any fun a => a.mag>err)
  let hv := v.map fun a => (⟨a.lo-err,a.hi+err⟩ : Box)
  return (hv,false)
end R4

#print axioms R4.rawDirection
