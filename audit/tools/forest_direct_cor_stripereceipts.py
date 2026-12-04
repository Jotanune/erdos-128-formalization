"""Check enlarged boxes spanning complete horizontal stripes and verify their event maps."""
import sys,json,time,subprocess
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from forest_direct_cor_trees import BASE,LEGACY,PACKAGE,residual
from forest_direct_cor_treereceipts import render,ensure as ensure_tree
from forest_direct_cor_delivery import HUB,check_file,packet,ensure as ensure_flat,digest
from forest_direct_correlated import remaining
from forest_direct_cor_stripes import STRIPES as TREES
from forest_direct_cor_flatstripes import STRIPES as FLAT
PREFIX='Main_ForestDirectCor'
def fast_cost(g):
    return sum((150+int(t.rsplit(';',1)[1])) if t[:2]=='c:' else (11+int(t.rsplit(';',1)[1])//3) if t[:2]=='p:' else 4 if t[:2]=='n:' else 1 for t in g['tokens'])
def bundles(kind,index):
    width=8 if kind=='Stripe' else 40
    folder=TREES if kind=='Stripe' else FLAT
    limit=207 if kind=='Stripe' else 807
    start=index*width
    if kind=='Stripe' and index>=11:
        start=88+(index-11)*40; width=40
    stop=min(limit,start+width)
    fs=[folder/f'{k:04}.json' for k in range(start,stop)]
    if not fs or not all(p.is_file() for p in fs):return
    total=0;rows=[];num=0
    for p in fs:
        d=json.loads(p.read_bytes());assert d['package']==digest(PACKAGE)
        available=set(d['source']);seen=set()
        for g in d['groups']:
            assert available.issuperset(g['events']) and not seen.intersection(g['events'])
            seen.update(g['events'])
            cost=fast_cost(g) if kind=='Stripe' else 42+g['proof']['n']
            if rows and total+cost>26000:
                yield f'{PREFIX}{kind}{index:03}_{num:03}',rows
                rows=[];total=0;num+=1
            total+=cost;rows.append(g)
    if rows:yield f'{PREFIX}{kind}{index:03}_{num:03}',rows
def run(kind,start,stop):
    for i in range(start,stop):
        work=list(bundles(kind,i))
        if not work:
            folder=TREES if kind=='Stripe' else FLAT
            width=8 if kind=='Stripe' else 40
            if (folder/f'{i*width:04}.json').exists():continue
            raise ValueError(f'Block {i} has not arrived')
        for n,g in work:(ensure_tree if kind=='Stripe' else ensure_flat)(n,g)
def coverage():
    originals={e:(tag,box) for e,tag,box in residual() if tag in LEGACY}
    originals.update({e:('momentos_directos',box) for e,box,_ in remaining()})
    out={}
    for kind,tf,till in [('Stripe',render,26),('FlatStripe',packet,21)]:
        modules={};events={};boxes=terminals=0
        for i in range(till):
            for name,rows in bundles(kind,i):
                decl=check_file(name,rows,tf)
                if not decl:continue
                modules[name]=decl
                for j,g in enumerate(rows):
                    b=g.get('box',g.get('region'))
                    for e in g['events']:
                        assert e in originals and e not in events
                        tag,rect=originals[e]
                        assert kind=='FlatStripe' and tag=='momentos_directos' or kind=='Stripe' and tag in LEGACY
                        assert len(b)==4 and all(F(l)<=a<=v<=F(h) for (a,v),(l,h) in zip(rect,b,strict=True))
                        events[e]=(name,j)
                    boxes+=1;terminals+=sum(t[0]!='s' for t in g['tokens']) if kind=='Stripe' else 1
        out[kind]=dict(events=events,modules=modules,boxes=boxes,terminals=terminals)
    return out
if __name__=='__main__':
    if sys.argv[1]=='verify':
        out=coverage();path=BASE/'build/forest-direct-cor-stripe-coverage.json'
        path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
        for key,d in out.items():print(key,len(d['events']),d['boxes'],len(d['modules']))
    else:run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
