"""Generate the Lean integer graph, packed Gram, and disjoint row instances."""
import argparse, io, json, math, zipfile
from fractions import Fraction as F
from pathlib import Path
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from control_intervals_witnesses import ROOT,SP,NAMES,S,banks,require

LEAN=ROOT/"lean_suite"
P="Main_ControlIntervals"
NS="SparseHalfSuite.ControlIntervals"
def val(q):
    f=F(q)
    return str(f.numerator) if f.denominator==1 else f"({f.numerator}/{f.denominator})"
def vector(v):
    return "#["+",".join(map(str,v))+"]"

def data(name,Id,g,r,H):
    n=len(g['units']);u=g["units"];masks=[0]*n
    for i,j in g["edges"]:masks[i]|=1<<j;masks[j]|=1<<i
    def prices(x):return [sum(x[j] for j in range(n) if (mask>>j)&1) for mask in masks]
    weight=[F(t) for t in r['half']];den=math.lcm(*(v.denominator for v in weight));f=[int(v*den) for v in weight]
    offset=max(0,-int(H.min()));v=H+offset
    lim=int(v.max());require(n*lim**2<2**64,"packed carries")
    sums=[int(x) for x in v.sum(axis=1)]
    err=[t+2*sum(u)**2*sum(int(h)**2 for h in hs) for t,hs in zip(r["damage_by_row"],H)]
    # Unsigned radix 2^64, one exact archived H column per arbitrary-precision integer.
    cols=["0x"+(v[:,k].astype("<u8").tobytes()[::-1]).hex().lstrip("0") for k in range(n)]
    cols=["0" if c=="0x" else c for c in cols]
    specs=(("mask","Nat",list(map(hex,masks))),("u","Int",u),("f","Int",f),("col","Nat",cols),
        ("dg","Int",prices(u)),("price","Int",prices(f)),("vSum","Int",sums),("errs","Int",err))
    defs="".join(f"def {key}Values : Array {typ} := {vector(vals)}\n" for key,typ,vals in specs)
    fields="\n".join(f"  {key} := fun i=>({key}Values[i.val]?.getD 0)" for key,typ,vals in specs)
    ns=NS+".Case"+Id
    return (f"import {P}Data\nnamespace {ns}\n"+defs+f"def book : Book {n} where\n"+fields+
        f"\n  N := {sum(u)}\n  D := {den}\n  S := {S}\n  med := {r['median_units']}\n  offset := {offset}\n  lim := {lim}\n  low := {val(r['physical_lower'])}\n  high := {val(r['physical_upper'])}\n"+
        f"#print axioms {ns}.book\nend {ns}\n")

def group(Id,start,count,compiled):
    ns=NS+".Case"+Id
    dec="native_decide" if compiled else "decide +kernel"
    return (f"import {P}Graph{Id}\nnamespace {ns}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+
        f"theorem rows{start:03d} : span book {start} {count}=true := by {dec}\n"+
        f"#print axioms {ns}.rows{start:03d}\nend {ns}\n")
def save(n,s):
    p=LEAN/(n+".lean")
    if p.exists() and p.read_text("utf8")==s:return
    p.write_text(s,encoding="utf8",newline="\n")

def generate_data():
    graphs={g["name"]:g for g in banks()}
    result=json.loads((ROOT/"build/control-intervals-rational.json").read_bytes())["controls"]
    with zipfile.ZipFile(SP/"r2_gram_witnesses.zip") as z:
        for i,name in enumerate(NAMES):
            g=graphs[name];r=result[name];Id=f"{i:02d}"
            with np.load(io.BytesIO(z.read(r["graph_id"])),allow_pickle=False) as ar:
                save(P+"Graph"+Id,data(name,Id,g,r,ar["H"]))

def write_group(i,start,count,compiled):
    Id=f"{i:02d}"
    save(P+f"Rows{Id}x{start:03d}",group(Id,start,count,compiled))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--group",nargs=3,type=int)
    p.add_argument("--compiled",action="store_true")
    a=p.parse_args()
    if a.group:write_group(*a.group,a.compiled)
    else:generate_data()
