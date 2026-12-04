"""Separate a nonphysical disjoint four-type law by two exhaustive, locally priced scalar branches."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from fractions import Fraction as F
import hashlib,sys,math,itertools
import numpy as np
from disjoint_four import ROOT,tables,prior,read,put
import range_four_check as audit
from compact_search import run as solve
R=ROOT/"branch4"
def raw(mask,t,side,j,independent=False):
    assert 0<mask<127 and 0<=j<7 and 0<t<1 and side in ("hi","lo")
    sign=1 if side=="hi" else -1
    v=[sign*(t.denominator*int(bool(mask&(1<<i)))-t.numerator) for i in range(7)]
    if independent:
        Q=audit.tables();a=sum(v[i]*Q[:,j,i].astype(object) for i in range(7))
    else:a=tables()[0][:,:,j].astype(object)@np.asarray(v,dtype=object)
    return a,70*t.denominator
def name(mask,t,side,j):
    return "B4S_"+str(mask)+"_"+str(t).replace("/","d")+"_"+side+"_"+str(j)
def pick(tag):
    R.mkdir(exist_ok=True);p,den=prior(tag);Q=tables()[0]
    M=(p@Q.reshape(410,-1).astype(object)).reshape(7,7)*F(1,70*den)
    mu=M.sum(axis=1);best=None
    for mask in range(1,64):
        v=np.asarray([int(bool(mask&(1<<j))) for j in range(7)])
        z=M@v
        for i,j in itertools.combinations(range(7),2):
            if mu[i]<=0 or mu[j]<=0:continue
            t=((z[i]+z[j])/(mu[i]+mu[j])).limit_denominator(8192)
            margins=z-t*mu
            if not (0<t<1 and min(margins)<0<max(margins)):continue
            score=min(max(margins),-min(margins))
            if best is None or score>best[0]:best=score,mask,t
    if best is None:raise ValueError("no split excludes the supplied law in both branches")
    score,mask,t=best;facts={}
    for side in ("hi","lo"):
        vals=[]
        for j in range(7):
            a,d=raw(mask,t,side,j);x,dx=raw(mask,t,side,j,True)
            assert d==dx and np.array_equal(a,x);vals.append(sum(a*p)/(d*F(den)))
        facts[side]=list(map(str,vals));assert min(vals)<0
    from rooted_cut_verify import named,types
    from collections import Counter
    lookup={tuple(sorted(sum(row) for row in g)):i for i,g in enumerate(types()[4][1])}
    controls={}
    for graph,G in named().items():
        tests=[]
        for weight in ([1]*len(G),[1+(5*i+2)%7 for i in range(len(G))]):
            counts=[0]*7
            for seq in itertools.combinations_with_replacement(range(len(G)),4):
                shape=tuple(sorted(sum(G[u][v] for v in seq) for u in seq))
                perm=24//math.prod(math.factorial(k) for k in Counter(seq).values())
                counts[lookup[shape]]+=perm*math.prod(weight[i] for i in seq)
            N=sum(weight)**4;assert sum(counts)==N
            z=F(sum(counts[j] for j in range(7) if mask&(1<<j)),N)
            sign=1 if z>=t else -1
            q=[sum(F(sign*(int(bool(mask&(1<<i)))-t)*counts[i]*counts[j],N*N) for i in range(7)) for j in range(7)]
            assert q==[sign*(z-t)*F(j,N) for j in counts] and min(q)>=0
            tests.append(dict(mass=z,minimum=min(q),sign=sign))
        controls[graph]=tests
    assert len(controls)==6
    data=dict(source=tag,mask=mask,t=str(t),minimum_both=str(score),prices=facts,compared=5740,physical=controls)
    put(R/(tag+"_gate.json"),data);print(tag,"subset",mask,"pivot",str(t),"min violation",float(score),flush=True)
    return data
def gate_data(tag):
    f=R/(tag+"_gate.json")
    return read(f) if f.is_file() else pick(tag)
def path_tag(tag,side):
    return "branch4/"+side+hashlib.sha256(tag.encode()).hexdigest()[:10]
def trial(tag,b,I,side):
    d=gate_data(tag);mask=d["mask"];t=F(d["t"]);l,h=map(lambda v:F(v.replace("d","/")),tag.split("_")[1:3])
    assert side in ("hi","lo")
    extra=[(name(mask,t,side,j),*raw(mask,t,side,j)) for j in range(7)]
    solve(b,I,path_tag(tag,side),[l,h],extra,12)
def verify_pair(tag,b,I):
    import floor_union as fu,verify_floor
    d=gate_data(tag);mask=d["mask"];t=F(d["t"]);lo,hi=map(lambda v:F(v.replace("d","/")),tag.split("_")[1:3]);receipts={}
    for side in ("hi","lo"):
        part=read(ROOT/(path_tag(tag,side)+"_partition.json"))
        if not part["accepted"]:continue
        n,l,h,_=part["accepted"][0];p=ROOT/(n+".json");src=read(p)
        assert [F(src[k]) for k in ("b","lo","hi","minimum_cut_cost")]==[b,lo,hi,I]
        assert not any(lab[0].startswith("OB4_") for lab,w in src["active_rows"])
        allowed={name(mask,t,side,j):j for j in range(7)}
        old=verify_floor.c4.extra
        def ext(k,bb,ll,hh):
            if k.startswith("B4S_"):
                assert k in allowed and (b,lo,hi)==(bb,ll,hh)
                a,den=raw(mask,t,side,allowed[k],True);return a*F(1,den)
            return old(k,bb,ll,hh)
        verify_floor.c4.extra=ext
        try:fu.enhanced(p,I)
        finally:verify_floor.c4.extra=old
        rec=fu.P/("external_counter_audit_"+p.name)
        rr=read(rec);assert rr["differences"]==0 and F(rr["certified_max"])<0 and rr["columns"]==src["columns"] and audit.digest(p)==rr["dual_sha"]
        receipts[side]=dict(file=p.name,sha=audit.digest(p),audit=rec.name,audit_sha=audit.digest(rec),terms=len(src["active_rows"]),maximum=rr["certified_max"])
    report=dict(b=b,lo=lo,hi=hi,I=I,mask=mask,pivot=t,branches=receipts,exhaustive=len(receipts)==2)
    put(R/(tag+"_replay.json"),report);print(tag,"branches replayed",len(receipts),flush=True)
if __name__=="__main__":
    mode,tag=sys.argv[1:3]
    if mode=="gate":pick(tag)
    elif mode=="solve":trial(tag,F(sys.argv[3]),F(sys.argv[4]),sys.argv[5])
    elif mode=="verify":verify_pair(tag,F(sys.argv[3]),F(sys.argv[4]))

