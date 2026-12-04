"""Contract each original dual with integer sparse columns and one common denominator.

The archive rounds several intermediate sums upwards. Here a single exact
rational contraction is compared separately to both archived, rounded vectors.
No optimizer is imported. The weights on all projected extensions remain the
ones in the certificate. Ties in a fibre may be broken arbitrarily.
"""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from math import lcm
from pathlib import Path
import re
import numpy as np
from colored_geometry_audit import BOX,read_archive
from colored_fixed_records import BASE,sha

OUT=BASE/"build/colored-exact-contraction"
SCALE=10**14
def read(p):return json.loads(p.read_bytes())
def put(p,b):
    if not p.exists() or p.read_bytes()!=b:
        temp=p.with_name(p.name+".tmp");temp.write_bytes(b);temp.replace(p)
def save(p,v):put(p,(json.dumps(v,ensure_ascii=False,separators=(",",":"))+"\n").encode())
def write_txt(p,s):put(p,s.encode())
def pkey(data):return hashlib.sha256(data.encode()).hexdigest()

def load_matrices():
    original=read_archive(BOX/"round3_integer_base.pkl.gz")
    geo=read_archive(BOX/"round3_local_products.pkl.gz")
    plain,masked=read_archive(BOX/"round3_integer_features.pkl.gz")
    matrices={k:v for k,v in original.items() if isinstance(v,tuple)}
    matrices.update(geo);matrices.update({"main"+k:(v[None,:],den) for k,(v,den) in plain.items()})
    masked={"aux"+k:(v[None,:],den) for k,(v,den) in masked.items()}
    for n,(_,den,m) in enumerate(original["PSD"]):matrices["gram"+str(n)]=(m,den)
    return [matrices,masked],original["PSD"]

def columns(mats,ncols):
    # The normalized unit coordinate is the first primitive, also on the marked side.
    keys={"1":(0,1,1)};vectors=[[(0,1)] for _ in range(ncols)]
    offset=1
    for name,(m,div) in sorted(mats.items()):
        if hasattr(m,"indptr"):
            n,c=map(int,m._shape);assert c==ncols and div>0
            for i in range(n):
                b,e=m.indptr[i:i+2]
                for col,v in zip(m.indices[b:e],m.data[b:e],strict=True):
                    if v:vectors[int(col)].append((offset+i,int(v)))
        else:
            assert m.ndim==2 and m.shape[1]==ncols;n=len(m)
            for i,row in enumerate(m):
                for col in np.flatnonzero(row):vectors[int(col)].append((offset+i,int(row[col])))
        keys[name]=offset,n,int(div);offset+=n
    return keys,vectors,offset

def coefficients(record,cert,keys,grams,tables):
    out=[Counter(),Counter()]
    def add(side,name,j,q):
        start,n,den=keys[side][name]
        assert 0<=j<n
        out[side][start+j]+=q/den
    den=int(cert["mult_den"]);sf=int(cert["factor_den"])
    weight_receipt=[]
    for side,groups in enumerate(record["sides"]):
        weights=Counter()
        for gid,j,n in cert["linear"][side]:
            if n:weights[(str(gid),j)]+=F(n,den)
        expected={}
        for gid,row in groups.items():
            for j,wt in row["weights"]:
                assert (gid,j) not in expected
                expected[gid,j]=F(wt)
                for name,v in row["terms"].items():add(side,name,j,F(v)*F(wt))
        assert dict(weights)==expected
        weight_receipt.append(len(weights))
    assert weight_receipt==record["nonzero"]
    factor_record=[]
    for k,(packed,(n,_div,_m)) in enumerate(zip(cert["ldl"],grams,strict=True)):
        L=np.zeros((n,n),dtype=object)
        assert len(packed)==n and sf>0
        for i,row in enumerate(packed):
            assert len(row)==i+1 and row[-1]>=1
            L[i,:i+1]=row
        G=L@L.T
        a,b=np.triu_indices(n)
        assert np.all(G==G.T)
        for ix,(i,j) in enumerate(zip(a,b)):
            add(0,"gram"+str(k),ix,F(int(G[i,j])*(1 if i==j else 2),sf*sf))
        factor_record.append(dict(width=n,scale=sf,triangle=[int(v) for row in packed for v in row]))
    marginal=[]
    if cert["phase"]!="pilot":
        for weights,tab,name in zip(cert["extra"],tables["cuts" if cert["phase"]=="cuts" else "alt"],("P_H5","P_H4"),strict=True):
            owner=list(map(int,tab["owner"]));rows=list(tab["rows"].values())
            assert weights and len(weights)==len(rows)
            factors=[F(w,den*int(div)) for w,(_,div) in zip(weights,rows,strict=True)]
            assert all(q>=0 for q in factors)
            common=lcm(*(q.denominator for q in factors))
            coeff=[int(q*common) for q in factors]
            prices=np.zeros(len(owner),dtype=object)
            for a,(nums,_) in zip(coeff,rows):
                assert len(nums)==len(owner)
                prices+=a*nums.astype(object)
            parents=keys[0][name][1];tops=[None]*parents
            for j,t in enumerate(owner):
                assert 0<=t<parents
                val=int(prices[j]);tops[t]=val if tops[t] is None else max(tops[t],val)
            assert all(t is not None for t in tops)
            for i,v in enumerate(tops):add(0,name,i,F(v,common))
            marginal.append(dict(name=name,common=common,weights=coeff,charges=list(map(int,prices)),upper=tops))
    return out,factor_record,marginal

def pack_columns(columns):
    return "|".join(",".join(str(a) for pair in col for a in pair) for col in columns)

def run():
    OUT.mkdir(exist_ok=True)
    data_file=BASE/"build/colored-linear-recipes.json";sums_file=BASE/"build/colored-per-type.json"
    d=read(data_file);sums=read(sums_file)
    raw,grams=load_matrices()
    files=("round3_integer_base.pkl.gz","round3_local_products.pkl.gz","round3_integer_features.pkl.gz",
           "round3_integer_cuts.pkl.gz","round3_integer_alt.pkl.gz","round3_features.pkl.gz")
    for f in files:assert sha(BOX/f)==sums["source_sha256"][f]
    actual_owner=list(map(int,read_archive(BOX/"round3_features.pkl.gz")["owner"]))
    assert len(actual_owner)==5927 and set(actual_owner)==set(range(1031))
    tables={k:read_archive(BOX/f"round3_integer_{k}.pkl.gz") for k in ("cuts","alt")}
    shape=[columns(raw[0],1031),columns(raw[1],5927)]
    keys=[part[0] for part in shape]
    cases={};atlas={}
    for side,(_,cols,size) in enumerate(shape):
        f=OUT/f"columns{side}.txt";text=pack_columns(cols);write_txt(f,text)
        atlas[str(side)]=dict(names=keys[side],leaves=len(cols),coordinates=size,components=sum(map(len,cols)),sha256=sha(f))
    write_txt(OUT/"owner.txt",",".join(map(str,actual_owner)))
    for ix,(case,record) in enumerate(sorted(d["proofs"].items())):
        filename=record["certificate"];assert re.fullmatch(r"round3_cert_[a-z0-9_.]+\.json",filename)
        path=BOX/filename;assert sha(path)==record["sha256"]
        cert=read(path);combined,Fblocks,projections=coefficients(record,cert,keys,grams,tables)
        save(OUT/f"structure{ix:02}.json",dict(factors=Fblocks,projections=projections))
        sides=[]
        pairs=sums["summands_by_type"][case];offset=Counter();base=[v for v,_ in pairs];marks=[]
        for t in actual_owner:
            marks.append(pairs[t][1][offset[t]]);offset[t]+=1
        assert [offset[i] for i in range(1031)]==[len(v) for _,v in pairs]
        for side,(_,cols,size) in enumerate(shape):
            co=combined[side];unit=lcm(*(v.denominator for v in co.values()))
            integral=[int(co[i]*unit) for i in range(size)]
            target=marks if side else base
            values=[sum(integral[k]*v for k,v in col) for col in cols]
            slack=[t*unit-v*SCALE for t,v in zip(target,values,strict=True)]
            assert min(slack)>=0,(case,side,min(slack))
            # The Lean checker recomputes every sparse dot product from these exact columns.
            stamp=f"{ix:02}{side}"
            inputs=','.join(map(str,integral));caps=','.join(map(str,target))
            write_txt(OUT/f"weights{stamp}.txt",inputs);write_txt(OUT/f"caps{stamp}.txt",caps)
            sides.append(dict(common_denominator=unit,min_scaled_slack=str(min(slack)),size=len(values),nonzero=sum(x!=0 for x in integral),
                              weight_sha256=pkey(inputs),ceiling_sha256=pkey(caps)))
        bound=F(sums["proofs"][case]["ceiling"])*SCALE
        assert bound.denominator==1 and max(a+max(m) for a,m in pairs)==int(bound)<0
        cases[case]=dict(archive=record["sha256"],sides=sides,negative_integer_ceiling=int(bound),
            factors_projections_sha256=sha(OUT/f"structure{ix:02}.json"))
    result=dict(source_sha256={f:sha(BOX/f) for f in files},linear_sha256=sha(data_file),ceiling_sha256=sha(sums_file),
                scale=SCALE,atlas=atlas,owner_sha256=sha(OUT/"owner.txt"),cases=cases)
    save(OUT/"manifest.json",result)
    return result

if __name__=="__main__":
    d=run();print(len(d["cases"]),[(s['coordinates'],s['components']) for s in d['atlas'].values()])
