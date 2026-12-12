#!/usr/bin/env python3
"""Check the packed six-position proof against the article supplement.

python -I -S -B second_pass.py path/to/anc path/to/formal/src path/to/three/verify_independent.py
All data are read only. The third argument is a pinned companion checker.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, gzip, json, sys, struct, importlib.util
def digest(b):return hashlib.sha256(b).hexdigest()
if not __debug__: raise RuntimeError("Enable assertion checking")
anc,src,ref=map(Path,sys.argv[1:])
assert digest(ref.read_bytes())=='2790e59ab02e1983a2b5094435b1df9056a0467edb69ee1ec073eb32e166324e'
spec=importlib.util.spec_from_file_location('reference',ref)
reader=importlib.util.module_from_spec(spec)
spec.loader.exec_module(reader)
db=src/'data/colours'
a=(anc/'density4859.json.gz').read_bytes()
raw=json.loads(gzip.decompress(a))
t=reader.read('4859')
assert digest(a)==t[-1]=='69798ebd6f99016a9bea3df3ee62c8cd5341e4e6268847150650eb3b78ccd973'
def seq(x,size,signed=False):
    assert len(x)%size==0
    s=[int.from_bytes(x[k:k+size],'little')for k in range(0,len(x),size)]
    if not signed:return s
    return [-(v//2)-1 if v%2 else v//2 for v in s]
def assert_block(b,k):
    x=(db/f'block{k:02d}.bin').read_bytes()
    n,root,nlabels=seq(x[:6],2)
    assert root==b['prefix'] and n==len(b['codes'])+1
    labels=x[6:6+nlabels]
    assert nlabels==max(b['codes'])+1
    assert {k:v for k,v in enumerate(labels) if v}=={v:k+1 for k,v in enumerate(b['codes'])}
    x=x[6+nlabels:]
    assert len(x)==18*n*n
    entries=seq(x[:12*n*n],12,True)
    factors=seq(x[12*n*n:],6,True)
    for i in range(n):
        for j in range(n):
            col=factors[i*n+j]
            ref=b['factors'][j-1][i-1] if min(i,j) else 0
            assert col==ref
            assert entries[i*n+j]==sum(factors[i*n+h]*factors[j*n+h] for h in range(n))
    return n*n
def assert_table(name,rs):
    x=(db/(name+'.bin')).read_bytes()
    width,n,cap=struct.unpack('<HHI',x[:8])
    ix=seq(x[8:8+4*n],4)
    assert len(ix)==n==len(rs) and ix==sorted(rs) and cap==max(rs)+1
    values=seq(x[8+4*n:],12)
    assert len(values)==width*(n+1)
    assert all(v==0 for v in values[:width])
    for i,key in enumerate(ix,1):
        packed=values[width*i:width*(i+1)]
        line=rs[key]
        if name!='toward':
            assert packed==line
            if name in ('E','J','V'): assert all(0<=v<=packed[0] for v in packed[1:])
            continue
        assert width==12
        for theta in (0,1):
            m,shift,*z=packed[theta*6:theta*6+6]
            c=line[14*(1-theta):14*(1-theta)+14]
            assert m==sum(c) and len(z)==4
            for j in range(4):
                signed=sum((c[2*k+1]-c[2*k]) for k,s in enumerate(reader.avoid) if s&1<<j)
                assert 0<=z[j]<=m and z[j]-shift==signed
    return n
def run():
    ns=sum(assert_block(b,i)for i,b in enumerate(raw['squares']))
    nt=sum(assert_table(k,s)for k,s in t[4].items())
    assert nt==1189
    # Compare independent deletion maxima with maxima inside each common
    # initial-position group. Their domains differ, even on a repeated site.
    report=json.loads((ref.parent/'residuals.json').read_bytes())
    vals={i:Q(v) for i,v in next(q for q in report if q['case']=='4859')['residuals']}
    assert len(vals)==307
    fives={v:reader.rows(t,*reader.decode(5,v)) for v in reader.legal(5)}
    results=[]
    legal=reader.legal(6)
    count=len(legal)
    for lead,old in vals.items():
        c,d=reader.decode(6,lead)
        mult=list(reader.relabel(c,d))
        assert len(mult)==4320
        keys={v for _,v in mult}
        assert keys<=legal
        legal.difference_update(keys)
        scores={}
        for v in keys:
            x,y=reader.decode(6,v)
            a=reader.rows(t,x,y)
            p,q=fives[reader.encode(x,y,range(5))]
            debit=10**24*(4859-20000*y[0][1])
            scores[v]=(4320*20000*(a+p)+debit,4320*20000*(a+q)+debit)
        sums=[[0,0] for _ in range(6)]
        for i,k in mult:
            a,b=scores[k]
            sums[i][0]+=a
            sums[i][1]+=b
        test=sum(max(w) for w in sums)
        new=Q(4859,20000)-Q(test,4320*20000*10**24)
        assert new>=old>Q(4859,20000) and test<0
        results.append((lead,test,str(new),str(old)))
    assert not legal
    print(json.dumps({'witness_sha256':t[-1],'reference_sha256':digest(ref.read_bytes()),
             'nblocks':len(raw['squares']),'padded_entries':ns,'padded_factor_values':ns,
             'nrows':nt,'simultaneous_shifts':2*len(t[4]['toward']),
             'views':count,'orbits':len(results),'positive_differences':sum(z[2]!=z[3]for z in results),
             'minimum_grouped':str(min(Q(z[2])for z in results)),
             'minimum_separate':str(min(Q(z[3])for z in results)),
             'maximum_test':max(z[1] for z in results),
             'results_key':['encoding','test','grouped','separate'],
             'results':results},indent=1))
if __name__=='__main__': run()
