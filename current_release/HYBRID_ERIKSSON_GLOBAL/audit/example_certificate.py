"""Generate an exact Bernstein subdivision and a Lean proof checked independently by ring."""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[v]='1'
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from upt import bounds,power_coefficients,strengthened_theta
here=Path(__file__).resolve().parent
b,d,k,l,cap = F(489,20000),F(0),F(1,8),F(1,4),F(3197,10000)
t=strengthened_theta(b,d,k,l,cap); b,k,l,w,R=bounds(b,d,k,l,cap)
p=power_coefficients(t,b,k,l,w,R)
bern=[sum(F(comb(i,j),comb(4,j))*p[j] for j in range(i+1)) for i in range(5)]
tiles=[]
def visit(L,H,c):
    if min(c)>=0:
        tiles.append((L,H,c));return
    assert H-L>F(1,4096)
    table=[c]
    while len(table[-1])>1:
        row=table[-1];table.append([(a+b)/2 for a,b in zip(row,row[1:])])
    mid=(L+H)/2
    visit(L,mid,[row[0] for row in table]);visit(mid,H,[row[-1] for row in reversed(table)])
visit(F(0),F(1),bern)
N=lambda x:f"({x} : ℝ)"
P=f"({N(t)} * {N(R)}*(h+{N(l)})^2*(1-h)-4*{N(l)}*{N(R)}*h*(1-h)+8*{N(l)}*{N(b)}*({N(w)}+{N(k)}*h)*h^2*(1+h))"
lines=["import Mathlib.Tactic.Linarith","import Mathlib.Tactic.Positivity","import Mathlib.Tactic.Ring","import Mathlib.Data.Real.Basic","namespace HybridEriksson",f"noncomputable def regionalExample (h : ℝ) : ℝ := {P}"]
for j,(lo,hi,c) in enumerate(tiles):
    terms=[f"{N(x*comb(4,i)/(hi-lo)**4)}*(h-{N(lo)})^{i}*({N(hi)}-h)^{4-i}" for i,x in enumerate(c)]
    lines.extend([f"private theorem tile{j} (h : ℝ) (hl : {N(lo)} ≤ h) (hr : h ≤ {N(hi)}) : 0 ≤ regionalExample h := by",
        f"  have hL : 0 ≤ h-{N(lo)} := sub_nonneg.mpr hl",f"  have hR : 0 ≤ {N(hi)}-h := sub_nonneg.mpr hr",
        f"  have he : regionalExample h = {' + '.join(terms)} := by","    unfold regionalExample","    ring","  rw [he]","  positivity"])
lines.extend(["theorem regional_example_valid (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : 0 ≤ regionalExample h := by"])
for j,(_,hi,_) in enumerate(tiles[:-1]):
    lines.extend([f"  by_cases z{j} : h ≤ {N(hi)}",f"  · exact tile{j} h "+("hl" if j==0 else f"(le_of_not_ge z{j-1})")+f" z{j}"])
lines.extend([f"  exact tile{len(tiles)-1} h (le_of_not_ge z{len(tiles)-2}) hr","end HybridEriksson","#print axioms HybridEriksson.regional_example_valid"])
(here/"RegionalExample.lean").write_text("\n".join(lines)+"\n",encoding="utf-8")
(here/"regional_example.json").write_text(json.dumps(dict(b=str(b),cap=str(cap),w0=str(w),kap=str(k),lambda_=str(l),R=str(R),theta_old=str(R/(R+2*w*b*l)),theta_new=str(t),tiles=[[str(a),str(b),list(map(str,g))] for a,b,g in tiles]),indent=2))
print(len(tiles),t)

