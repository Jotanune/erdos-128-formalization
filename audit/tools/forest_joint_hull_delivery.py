"""Lean instantiation and geometric membership of shared hulls on the x axis."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from forest_joint_clip_production import BASE, sectors
from forest_joint_hulls import FOLDER
from forest_direct_cor_treereceipts import render, ensure
from forest_direct_cor_delivery import check_file

WIDTH=8
def bundles(i):
    ps=[FOLDER/f"{j:04}.json" for j in range(WIDTH*i,min(853,WIDTH*(i+1)))]
    if not ps or not all(p.is_file() for p in ps):return
    rows=[g for p in ps for g in json.loads(p.read_bytes())['groups']]
    group=[];cost=0;part=0
    for g in rows:
        work=sum(2 if t[:2] not in ('c:','p:') else 24+int(t.rsplit(';',1)[1]) for t in g['tokens'])
        if group and cost+work>12500:
            yield f"Main_ForestJointFiber{i:03}_{part:02}",group
            part+=1;group=[];cost=0
        group.append(g);cost+=work
    if group:yield f"Main_ForestJointFiber{i:03}_{part:02}",group

def coverage(known):
    original=dict(sectors());observed=set();accepted=set();modules={};boxes=terminals=0
    ps=(BASE/'lean_suite/receipts').glob('Main_ForestJointFiber*.json')
    for i in sorted({int(p.stem.split('JointFiber',1)[1].split('_')[0]) for p in ps}):
        for name,rows in bundles(i):
            dec=check_file(name,rows,render)
            if not dec:continue
            modules[name]=dec
            for g in rows:
                box=tuple(tuple(map(F,ab)) for ab in g['box'])
                ids=set(g['events'])
                assert ids.isdisjoint(observed) and len(ids)==len(g['events'])
                observed.update(ids)
                for e in ids:
                    assert e in original and all(l<=a<=b<=h for (a,b),(l,h) in zip(original[e],box,strict=True))
                new=ids-known
                if new:
                    accepted.update(new);boxes+=1;terminals+=sum(t[0]!='s' for t in g['tokens'])
    from forest_dense_hulls import checked as dense_check
    dense=dense_check()
    modules.update(dense["modules"])
    fresh={e for e in dense["events"] if e not in known and e not in observed}
    new_rows={dense["events"][e] for e in fresh}
    boxes+=len(new_rows);terminals+=sum(dense["costs"][r] for r in new_rows)
    accepted.update(fresh);observed.update(dense["events"])
    return dict(leaves=len(accepted),boxes=boxes,terminals=terminals,already_covered=len(observed)-len(accepted),
                events=sorted(accepted),modules=modules)
if __name__=="__main__":
    for i in range(*map(int,sys.argv[1:])):
        for name,rows in bundles(i):ensure(name,rows)
