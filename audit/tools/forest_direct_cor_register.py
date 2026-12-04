"""One deduplicated historical-event-to-Lean-row map for the direct and clipped readers."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
from forest_direct_cor_delivery import BASE,HUB,PACKAGE,digest,remaining,batches,bundles as direct,render as fast,packet,check_file
from forest_direct_cor_treereceipts import bundles as cut,deeper_bundles,render as tree
from forest_direct_cor_stripereceipts import bundles as stripe
from forest_direct_cor_trees import LEGACY,residual
from forest_direct_cor_rescue_delivery import coverage as cited
from forest_direct_cor_tailreceipts import bundles as tail_direct
from forest_efficiency_worker import bind

def collect():
    original={e:('momentos_directos',b) for e,b,_ in remaining()}
    original.update({e:(tag,box) for e,tag,box in residual() if tag in LEGACY})
    assert len(original)==16280
    events={};tables={};counts={}
    def add(name,rows,fn,kind):
        decl=check_file(name,rows,fn)
        if not decl:return
        receipt=HUB/'receipts'/(name+'.json');saved=json.loads(receipt.read_bytes())
        tables[name]=dict(kind=kind,rows=len(rows),declaration=decl,tape=decl.rsplit('.',1)[0]+'.tape',
          source=saved['source'],olean=saved['olean'],receipt=digest(receipt))
        for j,g in enumerate(rows):
            rect=tuple(tuple(map(F,ab)) for ab in g.get('box',g.get('region')))
            if 'tags' in g:assert [original[e][0] for e in g['events']]==g['tags']
            for e in g['events']:
                tag,b=original[e]
                assert len(rect)==4 and all(l<=a<=v<=h for (a,v),(l,h) in zip(b,rect,strict=True))
                events.setdefault(e,[name,j])
    # Cheap priority and spatially shared records precede duplicate receipts.
    for n,r in cut(-2):add(n,r,tree,'clip')
    from forest_direct_cor_fused import groups as wide
    for kind,render,code in [('Direct',packet,'final'),('Clip',tree,'clip')]:
        for n,r in wide(kind):add(n,r,render,code)
    for i in range(26):
        for n,r in stripe('Stripe',i):add(n,r,tree,'clip')
    for n,r in tail_direct():add(n,r,tree,'clip')
    for n,r in batches(0):add(n,r,fast,'fast')
    for kind,till in [('Regular',36),('Empty',1)]:
        for i in range(till):
            for n,r in direct(kind,i):add(n,r,packet,'final')
    for i in [*range(44),-1]:
        for n,r in cut(i):add(n,r,tree,'clip')
    for i in range(16):
        for n,r in deeper_bundles(i):add(n,r,tree,'clip')
    linked=cited()
    for e,n in linked['events'].items():
        rp=HUB/'receipts'/(n+'.json');d=json.loads(rp.read_bytes())
        tables[n]=dict(kind='linked',rows=1,declaration=linked['modules'][n],tape=linked['modules'][n].rsplit('.',1)[0]+'.chain',
           source=d['source'],olean=d['olean'],receipt=digest(rp))
        events.setdefault(e,[n,0])
    from forest_direct_cor_layouts import groups, accepted, vector_map
    data,layouts=groups(); vm=vector_map(data,layouts)
    for i,rs in enumerate(layouts):
        cert=accepted(i,data,rs,vm)
        if not cert:continue
        n,ns,rec=cert; rp=HUB/'receipts'/(n+'.json')
        tables[n]=dict(kind='shelf',rows=len(rs),declaration=ns+'.verified',tape=ns+'.tape',shelf=ns+'.shelf',
            source=rec['source'],olean=rec['olean'],receipt=digest(rp))
        for j,g in enumerate(rs):
            rect=tuple(tuple(map(F,ab)) for ab in g['box'])
            if 'tags' in g:assert [original[e][0] for e in g['events']]==g['tags']
            for e in g['events']:
                tag,b=original[e]
                assert len(rect)==4 and all(l<=a<=v<=h for (a,v),(l,h) in zip(b,rect,strict=True))
                events.setdefault(e,[n,j])
    for e in events:
        k=original[e][0];counts[k]=counts.get(k,0)+1
    out=dict(archive=digest(PACKAGE),requested=len(original),covered=len(events),
        verification='Lean table receipts and exact Fraction containment for every mapped event; complete root topology is separate.',
        unmatched=sorted(set(original)-set(events)),
        counts=counts,tables=tables,events=events)
    families=BASE/'build/forest-direct-cor-candidate-families.json'
    if families.is_file():
        f=json.loads(families.read_bytes())
        assert f['archive']==out['archive'] and {int(e) for e in f['candidate_mechanism']}==original.keys()
        from collections import Counter
        out['candidate_census_sha256']=digest(families)
        out['certified_by_candidate_mechanism']=Counter(f['candidate_mechanism'][str(e)] for e in events)
    return out
def main():
    report=collect();dest=BASE/'build/forest-direct-cor-event-register.json';tmp=dest.with_suffix('.tmp')
    tmp.write_bytes((json.dumps(report,indent=2)+'\n').encode());tmp.replace(dest)
    print(report['covered'],report['counts'],len(report['tables']))
if __name__=='__main__':bind(int(sys.argv[1]));main()
