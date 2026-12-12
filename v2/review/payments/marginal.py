#!/usr/bin/env python3
"""Check all Mantel and one-sided anchored rows, with all coordinates."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from core import *

from direct import schedules, pricing, score
def run():
    assert cols(1108169199648,6)==read_atlas()[9]
    W={3,20,40}
    row=[0]*410
    row[40],row[106],row[262]=1,2,-1
    for j in range(410):
        count=sum((1-2*e)*ct for x,y,z,u,e,_,ct in tile(j)[9]if x in W and y in W)
        assert count==12*row[j]
    frames=schedules()
    field=fields()
    col=layout()
    X=[saved(j)for j in range(410)]
    allowed={}
    for index,key in [(2973,2),(3203,237)]:
        n,l,h,*_,act=frames[index]
        assert len(act)==2 and col[key][:2]==(n,act[0][0])
        v=pricing(field[n][3],act[0])
        assert tuple(t*1562500000 for t in v)==(1562500000,-24147660000,1313406250,-607628108880,0,0,0,0)
        allowed[key]=(l,[score(v,x[key])*Q(1562500000,2880001782426240) for x in X])
    out=[]
    total=Counter()
    for c in 'BCDE':
        l,h=map(Q,meta()[c]['support'])
        a,k=dict(B=(2996,2999),C=(27,29),D=(1771,1773),E=(1447,1449))[c]
        b,t=dict(C=(24,27),D=(1441,1445)).get(c,(0,0))
        for _,x in ledger(c):
            j=x['id']
            if not (a<=j<k or b<=j<t):continue
            entries=x['v']; nodes=x['nodes']
            assert len(entries)==410*(3 if c=='B' else 2)
            assert nodes==list(range(len(entries)//410))
            assert all(0<=i<(3 if c=='B'else 2) for i in nodes)
            active=[]
            for z in nodes:
                i=z
                v=entries[410*i:410*i+410]
                if not any(v):continue
                if a<=j<k:
                    assert v==row
                    active.append((z,'Mantel'))
                else:
                    hit=[q for q,(level,price)in allowed.items() if h<=level and price==v]
                    assert hit
                    active.append((z,'left_'+str(hit[0])))
            assert active
            total[c]+=1
            out.append((c,j,x['family'],active))
    assert total==dict(B=3,C=5,D=6,E=2)
    print(json.dumps(dict(programs=total,appearances=len(out),items=out),indent=1))

if __name__=='__main__': run()
