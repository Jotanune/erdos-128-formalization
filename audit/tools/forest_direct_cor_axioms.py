"""Reconstruct expected compiled decision sites from the independent archived tapes."""
from pathlib import Path
import re
from forest_direct_cor_delivery import HUB,bundles as direct,packet
from forest_direct_cor_tables import render as fast,batches,loadblock
from forest_direct_cor_treereceipts import bundles as cut,deeper_bundles,render as tree
from forest_direct_cor_stripereceipts import bundles as stripe
from forest_direct_cor_tailreceipts import bundles as tail
from forest_direct_cor_rescue_delivery import source as cited
from forest_direct_cor_joint_shelf import describe,packet as joint
from forest_direct_cor_layouts import groups,produce
PREFIX='Main_ForestDirectCor'

def expected_axioms():
    """Return {module: tuple of fully qualified direct sites}, set of printed consequences."""
    sites={};derived=set()
    def remember(name,source,keys,via=()):
        p=HUB/(name+'.lean')
        if not p.is_file():return
        assert p.read_bytes()==source.encode(),name
        ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')+'.'
        assert name not in sites and len(keys)>0
        sites[name]=tuple(ns+s for s in keys)
        derived.update(ns+v for v in via)
    def plain(render,items):
        for name,rows in items:
            if (HUB/(name+'.lean')).is_file():remember(name,render(name,rows)[1],['verified'])
    n=PREFIX+'Pilot1';plain(fast,[(n,loadblock(0)[:1])])
    plain(fast,batches(0))
    for k,n in [('Regular',36),('Empty',1)]:
        for i in range(n):plain(packet,direct(k,i))
    for i in range(-2,45):plain(tree,cut(i))
    for i in range(16):plain(tree,deeper_bundles(i))
    for i in range(26):plain(tree,stripe('Stripe',i))
    plain(tree,tail())
    from forest_direct_cor_fused import groups as wide
    plain(packet,wide('Direct'));plain(tree,wide('Clip'))
    for p in HUB.glob(PREFIX+'Cited*.lean'):
        key=p.stem.removeprefix(PREFIX+'Cited')
        d,name,_,src=cited(key)
        rs=[x['record'] for x in d['joint']]
        native=[term+'_ok' for term,group in [('plain',[r for r in rs if 'axes' not in r]),('smooth',[r for r in rs if 'axes' in r])] if group]
        remember(name,src,[*native,'layout'],['verified'])
    rr,_=describe()
    for r in rr:
        if r['kind']!='Plain':continue
        name,_,src=joint(r['kind'],[r])
        remember(name,src,['checked'],['verified'])
    if any(HUB.glob(PREFIX+'Vector*.lean')):
        from forest_direct_cor_vector_books import metadata,packet as vector,PAT
        vector_records,_,ranked=metadata()
        for f in HUB.glob(PREFIX+'Vector*.lean'):
            m=PAT.fullmatch(f.stem);assert m
            n,_,s=vector(vector_records,ranked,*map(int,m.groups()))
            remember(n,s,['checked'],['verified'])
    if any(HUB.glob(PREFIX+'Layout*.lean')):
        raw,groups_=groups()
        for i,rs in enumerate(groups_):
            if (HUB/(f'{PREFIX}Layout{i:03}.lean')).exists():
                result=produce(i,raw,rs);assert result
                n,_,s=result;remember(n,s,['verified'])
    return sites,derived

if __name__=='__main__':
    direct_sites,derived=expected_axioms()
    found={s.stem for s in HUB.glob(PREFIX+'*.lean') if re.search(r'\bby native_decide\b',s.read_text(encoding='utf-8'))}
    assert found==set(direct_sites),(found-set(direct_sites),set(direct_sites)-found)
    print(len(direct_sites),'modules,',sum(map(len,direct_sites.values())),'direct sites,',len(derived),'inherited theorem declarations')
