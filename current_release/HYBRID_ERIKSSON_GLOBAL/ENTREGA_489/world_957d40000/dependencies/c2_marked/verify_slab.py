"""Independent exact lifting of every active non-Eriksson row of one residual-free density slab."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from pathlib import Path
import math,json,sys,itertools,gzip,pickle
from fractions import Fraction as F
import numpy as np
from recheck_eriksson import verify
ME=Path(__file__).resolve().parent;H=ME.parent;D=H/"c2_global"
def read(p):return json.loads(p.read_bytes())
def gz(p):
    with gzip.open(p,"rb") as s:return pickle.load(s)
def run(path):
    d=read(path);lo,hi,b=(F(d[k]) for k in ("lo","hi","b"));assert F(3,125)<=b and F(1243,5000)<=lo<=hi<=F(3197,10000)
    dis=read(D/"independent_tables.json");assert dis["residue"]=="0"
    cuts=gz(D/"localcut.pkl.gz");grams=gz(H/"global"/"gram.pkl.gz");K=np.load(D/"edge_flags.npz")["K"]
    b6=read(H/"audit"/"bridge_tables.json");ct=np.array(b6["counts"]);edges=np.array(b6["edges"]);old=[];regional=np.zeros(410,dtype=object)
    mns=dict(C060a=(F(89,250),F(3557,100000)),C060b=(F(161,250),F(7559,100000)))
    for row in read(H.parent/"nexus_region4"/"cycle_086"/"slopes.json"):
        if not row["quiet"]:mns["C086"+row["id"]]=F(row["m"]),F(row["n"])
    for label,mu in d["active_rows"]:
        mu=F(mu);assert mu>0;key=label[0]
        if len(label)==4 and label[1] in ("L","S"):
            _,kind,values,co=label
            opt=dict(index=values[0]) if kind=="L" else dict(V=[values])
            assert key.startswith(("gram_","e2","t3_","t4_")) or key in ("nebase","edgesh","edgebase"),key
            old.append(dict(family=key,kind=kind,coeff=co,weight=str(mu),den=40320,**opt));continue
        if key in ("lower","upper"):
            k=label[1];assert 0<=k<38
            terms=[(np.array(edges[:,k],object),F(1)),(np.array(ct[:,k],object),-lo if key=="lower" else -hi)]
            if key=="upper":terms=[(a,-c) for a,c in terms]
            norm=28
        elif key in ("HC","mincut"):
            h=int(label[1]);sgn=label[-1];assert set(sgn)<=set("+-")
            v=np.array([1 if ch=="+" else -1 for ch in sgn]);E=cuts[h];Q=grams[6,h];assert E.shape==Q.shape==(410,len(v)**2)
            es=np.asarray(E.sum(axis=1)).ravel().astype(object);mass=np.asarray(Q.sum(axis=1)).ravel().astype(object);pair=(v[:,None]*v[None,:]).ravel()
            mono=E@((pair+1)//2)
            if key=="HC":
                ell=F(label[2]);assert ell>0 and hi/2>=4*b
                # Physical signed-cut expression: mono/2 + risk*(ell + h^2/ell)/2 - 2b*(1+h^2).
                risk=hi/2-4*b;terms=[(mono,F(1,2)),(mass,risk*ell/2-2*b),(Q@pair,risk/(2*ell)-2*b)]
            else:terms=[(mono,F(1,2)),(mass,-F(1,25))]
            norm=math.factorial(8)
        else:
            assert len(label)==2
            v=np.array([int(t) for t in label[1].split(",")],dtype=object);assert len(v)==10
            co=[-4*b,F(1,2),-F(1,2),0,0,0,0]
            if key=="variance_edge":co[5:]=[-4*b,4*b]
            elif key=="cut_R":co=[-F(2,25),F(1,2),-F(1,2),-F(1,2),F(4,47),0,0]
            else:m,n=mns[key];co[3:5]=[-m/2,n]
            v2=(v[:,None]*v[None,:]).ravel()
            terms=[(K[:,:,j].astype(object)@v2,c) for j,c in enumerate(co) if c];norm=math.factorial(8)
        for a,c in terms:regional+=a.astype(object)*(mu*c/norm)
    q=dict(b=b,hi=hi,all_terms=len(d["active_rows"]),name="slabcheck_"+path.stem[5:],rules=old,regional=regional,path=path,
      receipt=dict(maximum=d["exact"],ceilings=d["columns"]))
    verify(q["name"],supplied=q)
if __name__=="__main__":
    for name in sys.argv[1:]:run(ME/(name+".json"))

