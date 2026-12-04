"""Cross-check proportional optimizers by all rational stationary faces and exact physical halves."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations,permutations
from functools import lru_cache
import random,json,time,sys,hashlib
import signatures as code
HERE=Path(__file__).resolve().parent
def linear(matrix):
    n=len(matrix)
    a=[list(map(F,r)) for r in matrix]
    for j in range(n):
        pos=next((k for k in range(j,n) if a[k][j]),None)
        if pos is None:return None
        a[j],a[pos]=a[pos],a[j];v=a[j][j];a[j]=[t/v for t in a[j]]
        for k,r in enumerate(a):
            if k!=j and r[j]:
                c=r[j];a[k]=[r[h]-c*a[j][h] for h in range(n+1)]
    return [r[-1] for r in a]
def exact_faces(m,en,q):
    # Work in fractions of each class, including the zero signature. Gradient KKT
    # equations give every nonsingular interior stationary point. A singular stationary
    # face has a constant-energy affine line reaching a proper face.
    ids=[i for i in range(len(m)) if m[i]];best=None
    for st in product(range(3),repeat=len(ids)):
        F0=[i for i,v in zip(ids,st) if v==1];ones=[i for i,v in zip(ids,st) if v==2]
        rest=q-sum(m[i] for i in ones)
        if rest<0 or rest>sum(m[i] for i in F0):continue
        if not F0:
            sol=[]
        elif len(F0)==1:
            sol=[rest/m[F0[0]]]
        else:
            # Negative curvature on an interior feasible line is incompatible with a minimum.
            if any(not en[i][i] and not en[j][j] and code.getedge(en,i,j)>0 for i,j in combinations(F0,2)):continue
            coef=lambda i,j:code.getedge(en,i,j)*(1+int(i==j))
            table=[[coef(i,j) for j in F0]+[-m[i],-sum(coef(i,j) for j in ones)] for i in F0]
            table.append([m[j] for j in F0]+[0,rest]);s=linear(table)
            if s is None:continue
            sol=s[:-1]
        if any(not 0<=t<=1 for t in sol):continue
        f=[F(i in ones) for i in range(len(m))]
        for i,v in zip(F0,sol):f[i]=v
        val=sum((e*f[i]*f[j] for i,row in enumerate(en) for j,e in enumerate(row) if e),F(0))
        if best is None or val<best:best=val
    return best
def matrix(n,edges):
    A=[[0]*n for _ in range(n)]
    for i,j in edges:A[i][j]=A[j][i]=1
    return A
def named():
    out={};out["C5"]=matrix(5,[(i,(i+1)%5) for i in range(5)])
    out["C7"]=matrix(7,[(i,(i+1)%7) for i in range(7)])
    out["Wagner"]=matrix(8,[(i,(i+1)%8) for i in range(8)]+[(i,i+4) for i in range(4)])
    sets=list(combinations(range(5),2))
    out["Petersen"]=matrix(10,[(i,j) for i,j in combinations(range(10),2) if not set(sets[i])&set(sets[j])])
    out["Clebsch"]=matrix(16,[(i,j) for i,j in combinations(range(16),2) if (i^j).bit_count() in (1,4)])
    out["Grotzsch"]=matrix(11,[(i,(i+1)%5) for i in range(5)]+[(i,5+(i+t)%5) for i in range(5) for t in (-1,1)]+[(5+i,10) for i in range(5)])
    return out
def roots(G):
    n=len(G)
    for (a,b),(c,d) in combinations([(i,j) for i,j in combinations(range(n),2) if G[i][j]],2):
        if len({a,b,c,d})==4 and not any(G[v][z] for v in (a,b) for z in (c,d)):yield a,b,c,d
def build_gadget(pairs):
    # First two vertices make one root edge and the next two the other.
    n=4+len(pairs);es=[(0,1),(2,3)];A=matrix(n,es)
    for v,(i,j) in enumerate(pairs,4):
        for k in ([i-1] if i else [])+([j+1] if j else []):A[k][v]=A[v][k]=1
    return A
def true_beta(G,cap):
    # Enumerate filled vertex subsets and the possible sole partial site, using integer units.
    n=len(G);N=sum(cap);q=N  # weight of each site is 2*cap[i] in a universe of 2*N units
    counts=[2*c for c in cap];length=1<<n;mass=[0]*length;energy=[0]*length
    neigh=[[0]*length for _ in range(n)]
    minimum=(2*N)**2
    for s in range(length):
        if s:
            bit=s&-s;i=bit.bit_length()-1;prev=s^bit
            mass[s]=mass[prev]+counts[i];energy[s]=energy[prev]+counts[i]*neigh[i][prev]
            for j in range(n):neigh[j][s]=neigh[j][prev]+G[j][i]*counts[i]
        missing=q-mass[s]
        if missing<0:continue
        if not missing:minimum=min(minimum,energy[s]);continue
        for j in range(n):
            if not (s>>j&1) and missing<=counts[j]:minimum=min(minimum,energy[s]+missing*neigh[j][s])
    return F(minimum,(2*N)**2)
def witness_graphs():
    physical=named();pairs=list(code.SIG)
    # Include every signature with assigned doubletons; test positive interior pricing of 00.
    pairs=[(0,0)]+pairs
    A=build_gadget(pairs)
    for i,j in combinations(range(len(pairs)),2):
        v,w=4+i,4+j
        if code.allowed(code.SIG.index(pairs[i]),code.SIG.index(pairs[j])) and not any(A[v][l]*A[w][l] for l in range(len(A))):
            A[v][w]=A[w][v]=1
    physical["nine_gadget"]=A
    return physical
def run():
    start=time.monotonic();rec={};inc=[];ng=0;worst=F(10);discounted=0
    for i in range(9):
        inc.append([])
        for j in range(9):
            A=build_gadget([code.SIG[i],code.SIG[j]]);A[-1][-2]=A[-2][-1]=1
            tf=all(not(A[u][v] and A[v][w] and A[w][u]) for u,v,w in combinations(range(6),3))
            assert tf==code.allowed(i,j);inc[-1].append(int(tf))
    assert sum(map(sum,inc))==49
    for name,G in witness_graphs().items():
        n=len(G);rs=list(roots(G));checks=[]
        for cap in ([1]*n,[1+(3*i+2)%7 for i in range(n)]):
            beta=true_beta(G,cap);w=[F(k,sum(cap)) for k in cap]
            best=None;res_slack=None;four_count=0;ord_slack=[]
            for l,rt in enumerate(rs):
                ids,m,en=code.signature_data(G,w,rt);val,f=code.optimize_nine(m,en)
                actual=sum((w[i]*w[j]*f[ids[i]]*f[ids[j]] for i,j in combinations(range(n),2) if G[i][j]),F(0))
                assert actual==val and sum(w[i]*f[t] for i,t in enumerate(ids))==F(1,2)
                if l<1:assert val==exact_faces(m,en,F(1,2))
                centered=code.centered_completion(m,en,f);assert beta<=centered<=val
                discounted+=int(centered<val)
                b4=code.optimize_four(m,en);best=centered if best is None else min(best,centered)
                if b4:
                    v4,x=b4;assert v4>=val
                    u=sum(m[i] for i in (4,5,7,8));r=sum(code.getedge(en,i,j) for i,j in code.BLOCKS)
                    assert u*v4<=(1-u)*r
                    four_count+=1
                A=[i for i in range(n) if G[i][rt[0]]];B=[i for i in range(n) if G[i][rt[1]]]
                a=sum(w[i] for i in A);b=sum(w[i] for i in B);r=1-a-b
                c=sum(w[i]*w[j] for i in A for j in B if G[i][j]);P=sum(w[i]*w[j] for i,j in combinations(range(n),2) if G[i][j])
                if max(a,b)<=F(1,2) and r:
                    s=(F(1,2)-max(a,b))/r;gain=code.fixed_mean_gain(s,m[1],m[2],en[1][2])
                    slack=s*(1-s)*(P-c)-gain-beta
                    assert slack>=0
                    res_slack=slack if res_slack is None else min(res_slack,slack)
                if max((sum(w[j]*G[i][j] for j in range(n)) for i in range(n)),default=0)<=F(2,5):
                    M=F(2,5);t=F(5,12)
                    z0=F(1,6);K=F(125,144)
                    for kappa in (F(0),F(1,160),F(2,125)):
                        assert 2*K*kappa<=z0**2
                        assert (P-c)/4-K*(2*kappa*en[1][2]-kappa**2)>=beta
                    assert (P-c)/4-t*t*m[1]*m[2]*en[1][2]>=beta
                    flat=P/4-sum(m[i]*m[j]*code.getedge(en,i,j) for i,j in ((4,8),(5,7),(3,6),(1,2)))/(4*M*M)
                    assert flat>=beta;ord_slack.append(min((P-c)/4-t*t*m[1]*m[2]*en[1][2],flat)-beta)
            checks.append(dict(beta=beta,min_centered=best,roots=len(rs),applicable_four=four_count,min_residual_slack=res_slack,min_order8_slack=min(ord_slack,default=None)))
        rec[name]=checks
    # Nonuniform TF graph with positive weights: four matching references and four intersection sites.
    pairs=[(1,1),(2,2),(1,2),(2,1)];W=build_gadget(pairs)
    W[4][5]=W[5][4]=W[6][7]=W[7][6]=1
    cap=[5,5,5,5,7,6,5,4];w=[F(c,sum(cap)) for c in cap];ids,m,en=code.signature_data(W,w,(0,1,2,3))
    u=sum(m[i] for i in (4,5,7,8));e=en[4][8]+en[5][7];v,xx=code.optimize_four(m,en);ag=(1-u)*e/u
    assert u>F(1,2) and v<ag and v>0
    # Compare independently on every feasible four-block quota for tiny masses, including zeros.
    for mass in product(range(3),repeat=4):
        if not sum(mass):continue
        m=[F(0)]*9;en=[[F(0)]*9 for _ in range(9)]
        for t,k in zip(mass,(4,8,5,7)):m[k]=F(t,sum(mass))
        for i,j in code.BLOCKS:en[i][j]=m[i]*m[j]*(F(1,3) if i==4 else F(5,6))
        for k in range(2*sum(mass)+1):
            q=F(k,2*sum(mass));v0,xx=code.optimize_four(m,en,q)
            assert v0==exact_faces(m,en,q)
            ng+=1
    out=dict(incidence=inc,allowed_unordered=25,graph_tests=rec,all_quota_comparisons=ng,centered_strict_instances=discounted,
             strict_example=dict(root=[0,1,2,3],caps=cap,U=u,cross_energy=e,eriksson_aggregate_ceiling=ag,four_exact=v),
             elapsed=time.monotonic()-start)
    (HERE/"physical_receipt.json").write_text(json.dumps(out,default=str,indent=2),encoding="utf-8")
    print("verified",ng,"arbitrary quotas; 7 graphs; strict example",v,ag,"seconds",out['elapsed'])
if __name__=="__main__":run()


