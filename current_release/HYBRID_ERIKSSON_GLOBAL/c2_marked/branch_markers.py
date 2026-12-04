"""Separate a four-type scalar branch using cut, purchase and rooted square budgets on four fresh sites."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from functools import lru_cache
from fractions import Fraction as F
import itertools,math
import numpy as np
from disjoint_four import ROOT,tables,prior,put,read,slabs
from range_four_check import tables as table2
from four_cut_product import kernels
import quartet_rows
import scalar_branch as branch

@lru_cache(None)
def gram(t,ind):
    gs=slabs.graphs()[4][1];Q=np.zeros((7,4,4),dtype=int)
    for k,g in enumerate(gs):
        if ind:
            for a,c in itertools.permutations(range(4),2):
                if int(g[a][c])!=t:continue
                u,v=[i for i in range(4) if i not in (a,c)]
                s=int(g[a][u])+2*int(g[c][u]);j=int(g[a][v])+2*int(g[c][v])
                Q[k,s,j]+=1;Q[k,j,s]+=1
        else:
            for a,c,u,v in itertools.permutations(range(4)):
                if int(g[a][c])==t:Q[k,int(g[a][u])+2*int(g[c][u]),int(g[a][v])+2*int(g[c][v])]+=1
    return Q
def marker(label,b,l,h,I,ind):
    if label.startswith("budget"):
        return quartet_rows.coeffs(l,h,I,ind)[label[6:]]
    if label.startswith("gram"):
        t=int(label[4]);v=list(map(int,label[5:].split(".")))
        assert t in (0,1) and len(v)==4 and any(v)
        return gram(t,ind).reshape(7,16).astype(object)@np.outer(v,v).ravel()*F(1,24)
    assert label.startswith("mc") or label.startswith("hc")
    t=int(label[2]);ss=tuple("mzp".index(c)-1 for c in label[3:7])
    assert len(ss)==4 and t in (0,1)
    mass,mono,dot=kernels(t,ss,ind).T
    if label.startswith("mc"):return (mono*F(1,4)-I*mass)*F(1,24)
    ell=F(label[7:].replace("d","/"));assert ell>0 and 8*b<=l<h
    risk=h/2-4*b
    return (mono*F(1,4)+(risk*ell/2-2*b)*mass+(risk/(2*ell)-2*b)*dot)*F(1,24)
def bare(b,l,h,I):
    for k in ("S","N","L","LR","U","UT","UR","box","sql","sqm","sqh","lo","hi"):yield "budget"+k
    for t in (0,1):
        for v in itertools.product((-1,0,1),repeat=4):
            if tuple(-x for x in v)<v:continue
            bits=str(t)+"".join("mzp"[x+1] for x in v)
            yield "mc"+bits
            for ell in (F(1,2),F(1),F(3,2)):yield "hc"+bits+str(ell).replace("/","d")
def quote(key,b,l,h,I,mask,pivot,side,ind):
    pref,ms,threshold,sign,lab=key.split("_")
    assert pref=="BR4" and int(ms)==mask and F(threshold.replace("d","/"))==pivot and sign==side
    assert 8*b<=l<h<=F(1,2) and 0<I<=F(2,47)
    u=np.array([(int(bool(mask&(1<<i)))-pivot)*(1 if side=="hi" else -1) for i in range(7)],dtype=object)
    v=marker(lab,b,l,h,I,ind);Q=table2() if ind else tables()[0];uv=np.outer(u,v).ravel()
    den=math.lcm(*(z.denominator for z in uv));num=np.asarray([int(z*den) for z in uv],dtype=object)
    return Q.reshape(410,-1).astype(object)@num,70*den
def rows(tag,b,l,h,I,mask,pivot,side):
    p,d=prior(tag);Q=tables()[0];M=(p@Q.reshape(410,-1).astype(object)).reshape(7,7)*F(1,70*d)
    u=np.array([F(int(bool(mask&(1<<i))))-pivot for i in range(7)],dtype=object)
    D=(1 if side=="hi" else -1)*(u@M)
    bank=set(bare(b,l,h,I))
    for root in (0,1):
        mat=(D@gram(root,False).reshape(7,-1)).reshape(4,4)
        vals,V=np.linalg.eigh(mat.astype(float))
        for val,v in zip(vals,V.T):
            if val<0:
                v=np.rint(v*10000).astype(int);v//=math.gcd(*v)
                bank.add("gram"+str(root)+".".join(map(str,v)))
    vecs=set();prices=[]
    for lab in sorted(bank):
        v=marker(lab,b,l,h,I,False);j=tuple(v);sc=max(map(abs,j))
        if sc==0 or j in vecs:continue
        vecs.add(j);price=D@v
        prices.append((float(price/sc),lab,price))
    prices.sort()
    selected={k for _,k,_ in prices[:52]}
    selected.update("budget"+k for k in ("S","N","L","LR","U","UT","UR","box","sql","sqm","sqh","lo","hi"))
    extra=[]
    for lab in sorted(selected):
        key="BR4_"+str(mask)+"_"+str(pivot).replace("/","d")+"_"+side+"_"+lab
        a,dd=quote(key,b,l,h,I,mask,pivot,side,False);v,dv=quote(key,b,l,h,I,mask,pivot,side,True)
        assert np.array_equal(a*dv,v*dd)
        extra.append((key,a,dd))
    return extra,dict(total=len(prices),negative=sum(z<0 for _,_,z in prices),selected=len(extra),minimum=prices[0][2],choice=prices[0][1],compared=410*len(extra))

