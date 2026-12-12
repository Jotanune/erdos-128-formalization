#!/usr/bin/env python3
"""Compare the mathematical data with the exact constants in Density.Data.

Run python -I -S -B check_tables.py ANC FORMAL_SRC after check_directed.py.
No files under ANC or FORMAL_SRC are executed. Binary words are decoded from
the explicit field widths, independently of the payload writer.
"""
from pathlib import Path
import sys
import re
import json
from hashlib import sha256
from fractions import Fraction as Q
from itertools import combinations as choose
from collections import Counter
from math import lcm, factorial
sys.path.insert(0,str(Path(__file__).resolve().parent))
import independent as a

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def signed(x):
    return (x>>1)^-(x&1)

class Reader:
    def __init__(self,path):
        self.data=path.read_bytes()
        self.start=0
    def words(self,n,b,s=False):
        k=self.start
        self.start+=b*n
        assert self.start<=len(self.data)
        vals=[int.from_bytes(self.data[i:i+b],'little') for i in range(k,self.start,b)]
        return [signed(x) for x in vals] if s else vals
    def released(self):
        assert self.start==len(self.data)

def flag(T,x):
    r=len(T); d=(8-r)//2
    m=(1<<r)-1
    sig=tuple((x>>(r*i))&m for i in range(d))
    if any(u not in a.independent(T) for u in sig):
        return None
    h=x>>(r*d)
    mates=[0]*d
    for i,(l,k) in enumerate(choose(range(d),2)):
        if (h>>i)&1:
            if sig[l]&sig[k] or mates[l]&mates[k]:
                return None
            mates[l]|=1<<k
            mates[k]|=1<<l
    return a.column(T,sig,h)

def grams(L,root,path,U,report):
    rd=Reader(path)
    n,index,h=rd.words(3,2)
    assert n==len(U) and index==root
    d=(8-len(L.T))//2
    assert h==1<<(d*len(L.T)+d*(d-1)//2)
    tags=rd.words(h,1)
    matrix=rd.words(n*n,16,True)
    block=rd.words(n*n,6,True)
    rd.released()
    z=sorted(L.cols)
    assert len(z)==n
    for i,q in enumerate(tags):
        v=flag(L.T,i)
        if v is not None:
            assert q<n and z[q]==v, (path.name,i,v,q,z[q])
            report['admissible_flag_tags']+=1
    for i,c in enumerate(zip(*U,strict=True)):
        assert c==tuple(block[i*n:(i+1)*n])
        for j in range(n):
            assert matrix[i*n+j]==sum(t*u for t,u in zip(c,block[j*n:(j+1)*n],strict=True))
    report['gram_entries']+=n*n
    report['gram_factors']+=1

def address(x,y,b):
    assert x<=y
    return b+2*x+128*y

def seals(L,key,path,Z,prices,rows,weights,output,report):
    rd=Reader(path)
    index,n,m,x,b,y,d=rd.words(7,2)
    assert index==key and m==1<<len(L.T) and n==len(rows)
    low,Nlo,high,Nhi=rd.words(4,24)
    specs=[rd.words(10,24) for _ in range(n)]
    vectors=[rd.words(4*m,4,True) for _ in range(n)]
    heads=rd.words(x,2); back1=rd.words(b,2)
    tails=rd.words(y,2); back2=rd.words(d,2)
    cached=rd.words(x*y,16,True)
    rd.released()
    six=len(L.T)==6
    factor=factorial(8)*10**6
    if six:
        j=2*Z
        assert low==weights[j]*factor and high==weights[j+1]*factor
        t,s=L.densities
        mul=2*len(a.label(L.T)[1])
        assert Nlo==mul*max(abs(21*s[i]-4*t[i]) for i in range(410))
        assert Nhi==mul*max(abs(7751*t[i]-32249*s[i]) for i in range(410))
        report['density_rows']+=2
    else:
        assert low==high==0 and Nlo==Nhi==1
    for spec,vector,(i,row) in zip(specs,vectors,rows,strict=True):
        rid,D,a0,k,L0,c,split,D2,mult,base=spec
        rate=tuple(Q(signed(v),D) for v in (a0,k,L0,c))
        assert prices[rid]==rate==tuple(map(Q,row[3:7]))
        assert D>0 and D2>0
        assert mult==factor*weights[i+76]
        sig=list(L.mask); zero=[0]*len(sig)
        if len(row)==11:
            q,p,z,t=row[7:]
            cut=Q(t)
        else:
            q,p,z,cut=(row[7] if not six else zero),zero,zero,Q(0)
        assert Q(signed(split),D2)==cut
        wanted=dict(zip(sig,zip(row[1],z,q,p,strict=True),strict=True))
        for h in range(m):
            assert tuple(vector[4*h:4*h+4])==wanted.get(h,(0,0,0,0)),(path.name,i,h)
        # Compare denominators only up to the homogeneity of their row.
        # The two readers need not have chosen the same clearing factor.
        price=a.Charges(row,L)
        norm=max(map(abs,price.general(L)))
        D0=lcm(4,*(v.denominator for v in rate))
        assert norm>0
        assert base*D0*cut.denominator**2==norm*2*D*D2**2,(path.name,i,base,norm)
        report['six_purchases' if six else 'four_purchases']+=1
        report['mask_cells']+=m
    masks=list(L.mask)
    positions=set()
    for z,hosts in L.uses.items():
        e,i,j=z[:3]
        u=address(masks[i],masks[j],e)
        v=0 if six else address(masks[z[3]],masks[z[4]],0)
        r=back1[u]
        s=back2[v]
        assert heads[r]==u and tails[s]==v
        h=r*y+s
        assert h not in positions
        positions.add(h)
        for g,f in hosts.items():
            output[g]+=f*cached[h]
    assert len(positions)==len(cached)
    report['read_coordinates']+=len(positions)
    report['charge_tables']+=1

def verify(anc,source):
    c,_,report=a.load(anc)
    F=source/'data/density'
    rates=(source/'Tariff/Rates.lean').read_text(encoding="utf-8")
    prices=[tuple(Q(int(p),int(q))for p,q in re.findall(r'(-?\d+)/\((\d+):ℚ\)',s))for s in re.findall(r'⟨(.+?)⟩',rates)]
    assert len(prices)==len(set(prices))==334 and all(len(r)==4 for r in prices)
    catalog=a.hosts()
    tally=Counter()
    result=[0]*410
    files={}
    for k in (0,2,4,6):
        E=a.partition(catalog,k)
        for l,(entry,root) in enumerate(zip(E,catalog[k],strict=True)):
            U=c['fac']['factors'][tally['gram_factors']]
            file=F/f'g{k}_{l}.bin'
            files[file.name]=sha256(file.read_bytes()).hexdigest()
            grams(entry,root,file,U,tally)
            h=a.gram(entry,U)
            for i,v in enumerate(h):
                result[i]+=v
            if k>=4:
                ref=c['six_template_order'][l] if k==6 else l
                rows=[(i,r) for i,r in enumerate(c['policies']) if r[0]==ref and (len(r)==7)==(k==6)]
                file=F/f's{k}_{l}.bin'
                files[file.name]=sha256(file.read_bytes()).hexdigest()
                seals(entry,root,file,ref,prices,rows,c['fac']['weights'],result,tally)
    assert tally['gram_factors']==48 and tally['charge_tables']==45
    assert tally['density_rows']==76 and tally['six_purchases']==717 and tally['four_purchases']==1572
    assert len(files)==93
    data=(source/'Density/Data.lean').read_text(encoding="utf-8")
    assert set(re.findall(r'"data/density/(\w+\.bin)"',data))==set(files)
    direct=json.loads(Path(__file__).with_name('directed.json').read_bytes())
    assert result==direct['totals'] and max(result)<0
    report.update({'checks':dict(tally),'binary_input_sha256':a.fingerprint(files),
                   'tariffs':len(prices),'total_sha256':a.fingerprint(result)})
    return report

if __name__=="__main__":
    if len(sys.argv)!=3:
        raise SystemExit("usage: python -I -S -B check_tables.py PATH_TO_ANC FORMAL_SRC")
    print(json.dumps(verify(Path(sys.argv[1]),Path(sys.argv[2])),indent=2,sort_keys=True))
