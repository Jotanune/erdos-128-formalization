import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r2_adversary import *
src="""import R2_Gram
import R2_Replay
import Std.Internal.Rat
namespace R2Controls
open SpectralReplay
def pop : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => if x==0 then 0 else 1 + pop k (x &&& (x-1))
/-- Verify a Gram dual and a balanced sign primal with equal objectives.
Rows of H are n(A+tI)-(d+t)J. The identity checked entrywise is
H H' + h J = n² (r+t) (A+tI). The positive coefficient h is supplied. -/
def strong (g : Graph) (side d t r h : Nat) : Bool := Id.run do
  let n := g.units.size
  if !g.valid || !g.units.all (· == 1) || 2*pop n side != n then return false
  let mut uncut := 0
  for i in List.range n do
    if pop n g.rows[i]! != d then return false
    for j in List.range n do
      let a := if g.adj i j then 1 else 0
      let δ := if i==j then 1 else 0
      let comm := pop n (g.rows[i]! &&& g.rows[j]!)
      if n*n*(comm+2*t*a+t*t*δ)+h != n*(d+t)^2+n*n*(r+t)*(a+t*δ) then return false
      if i<j && a==1 && side.testBit i==side.testBit j then uncut := uncut+1
  return t<d && 4*uncut==n*(d-t)
"""
rows={r["name"]:r for r in oldrows()};pot={r["name"]:r for r in read("potential.json")}
for idx,(name,d,t,r,h) in enumerate([("Clebsch",5,3,1,2),("Higman_Sims",22,8,2,3)]):
    row=rows[name];n=len(row["units"]);bits=[0]*n
    for i,j in row["edges"]:bits[i]|=1<<j;bits[j]|=1<<i
    x=pot[name]["doubled_half"];assert set(x)=={0,2}
    src+=f"def g{idx} : Graph := ⟨{row['units']},{bits}⟩\n".replace("⟨[","⟨#[").replace(",[",",#[")
    side=sum(1<<j for j,v in enumerate(x) if v)
    src+=f"theorem dualPrimal{idx} : strong g{idx} {side} {d} {t} {r} {h*n*n}=true := by decide +kernel\n#print axioms dualPrimal{idx}\n"
src+="""
open Std.Internal in
theorem examples :
  ((5-3:Rat)/(2*16))=1/16 ∧ ((22-8:Rat)/(2*100))=7/100 ∧
  ((4*(16/625)+4*(69/500)*(4/25))/(8*(1+4/25)*(1+4/25)):Rat)=149/8410 ∧
  (8/625:Rat)<1/50 := by decide
end R2Controls
"""
# Compute the literal independently.
m=F(4,25);v=(4*F(16,625)+4*F(69,500)*m)/(8*(1+m)**2)
src=src.replace("149/8410",str(v))
(P/"lean/R2_Controls.lean").write_text(src,encoding="utf-8")
