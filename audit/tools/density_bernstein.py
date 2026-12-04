"""Generate eight real polynomial identities from the archived exact Bernstein grids."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json
from catalogue_density_certificate import coefficients
BASE=Path(__file__).resolve().parents[1]
def rat(v):
    v=Q(v)
    return str(v.numerator) if v.denominator==1 else f"({v.numerator}/{v.denominator})"
def axis(j,n,letter):
    terms=[]
    if j:terms.append(letter if j==1 else f"{letter}^{j}")
    if n-j:terms.append(f"(1-{letter})"+("" if n-j==1 else f"^{n-j}"))
    return "*".join(terms) or "1"
def create(i,row):
    lo,hi=[Q(a,1000) for a in row["x_per_mille"]]
    l,r=map(Q,row["P"]);t="true" if row["cap"]=="diluted" else "false";which=row["polynomial"]
    cc=coefficients(lo,hi,l,r,row["cap"],which)
    assert sha256("\n".join(map(str,cc)).encode()).hexdigest()==row["vector_sha256"]
    low=Q(row["printed_lower_bound"])
    assert min(cc)==Q(row["minimum"]) and 0<low<=min(cc)
    dx,dy=(10,5) if which else (3,2)
    f=f"A{which}"
    body=["import Main_DensityBernstein","namespace SparseHalfSuite.DensityWindow","noncomputable section",f"namespace Box{i}"]
    rnames=[]
    for j in range(dx+1):
        a=[]
        for k in range(dy+1):
            coef=(cc[j*(dy+1)+k]-low)*comb(dx,j)*comb(dy,k)
            if coef:a.append(rat(coef)+"*"+axis(k,dy,'v'))
        body.append("def r"+str(j)+" (v : ℝ) : ℝ := "+" + ".join(a or ["0"]))
        rnames.append(f"r{j}")
    body+=["def excess (u v : ℝ) : ℝ := "+" + ".join(x+" v*"+axis(j,dx,"u") for j,x in enumerate(rnames)),
        f"theorem identity (u v : ℝ) : {f} ({rat(lo)}+({rat(hi-lo)})*u) ({rat(l)}+({rat(r-l)})*v) (cap {t} ({rat(l)}+({rat(r-l)})*v)) = {rat(low)}+excess u v := by",
        "  unfold "+f+(" A0 U" if which else "")+" H B T S"+(" N" if which else "")+" cap excess "+" ".join(rnames),
        "  simp only [if_true, Bool.false_eq_true, if_false]","  ring",
        f"theorem positive {{x p : ℝ}} (xl : {rat(lo)}≤x) (xh : x≤{rat(hi)}) (pl : {rat(l)}≤p) (ph : p≤{rat(r)}) : 0 < {f} x p (cap {t} p) := by",
        "  obtain ⟨u,ul,uh,xu⟩:=affine_coordinate (by norm_num) xl xh","  obtain ⟨v,vl,vh,pv⟩:=affine_coordinate (by norm_num) pl ph",
        "  rw [xu,pv]","  norm_num only at *","  have hu : 0≤1-u:=sub_nonneg.mpr uh","  have hv : 0≤1-v:=sub_nonneg.mpr vh",
        "  have e : 0≤excess u v := by","    unfold excess "+" ".join(rnames),"    positivity",
        f"  have h:=identity u v","  norm_num only at h","  nlinarith only [h,e]",
        f"end Box{i}","end","end SparseHalfSuite.DensityWindow",f"#print axioms SparseHalfSuite.DensityWindow.Box{i}.identity",
        f"#print axioms SparseHalfSuite.DensityWindow.Box{i}.positive",""]
    return "\n".join(body)
if __name__=="__main__":
    d=json.loads((BASE/"build/catalogue-density-certificate.json").read_bytes())
    for i,r in enumerate(d["rational_receipts"]):
        (BASE/"lean_suite"/f"Main_DensityBernsteinBox{i}.lean").write_bytes(create(i,r).encode())
