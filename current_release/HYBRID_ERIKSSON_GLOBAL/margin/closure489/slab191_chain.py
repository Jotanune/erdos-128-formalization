import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="1"
from lift239_math import *
B=F(191,8000);D=H/'ENTREGA_489/world_191d8000'
def main():
    s=get(D/'FREEZE.json');assert sha(D/'FREEZE.json')=='b34ab152a438f46bcc7395b81305c63c1663e6e838197ae0d1428d2e9930f60e'
    assert F(s['target'])==B and s['density_required']==[str(8*B),'1/2'] and not s['holes']
    deps=s['dependencies'];assert all(sha(D/'dependencies'/k)==v for k,v in deps.items())
    assert all(sha(D/k)==v for k,v in s['files'].items())
    frames=[];global_floors=[(F(19,800),F(196871,5000000),'Floor2375.lean')]
    for x in get(D/'dependencies/c2_marked/intermediate_floors.json'):
        if F(x['B']) in [F(191,8000),F(477,20000)]:
            label='FloorPrice'+x['B'].replace('/','D')+'.lean'
            assert 'c2_marked/'+label in deps
            global_floors.append((F(x['B']),F(x['floor']),label))
    assert len(global_floors)==3
    proofset=set()
    for k in deps:
        if '/density_band/' not in k or not k.endswith('.json'):continue
        r=get(D/'dependencies'/k);b=F(r['T']);lr=list(map(F,r['rho']));ii=list(map(F,r['cut']))
        assert F(r['second']['minimum'])>0 and (r['first']['margin']=='None' and r['first']['counts'].get('proved',0)==0 or F(r['first']['margin'])>0)
        assert all(any(j.endswith('/'+x) and q==y for j,q in deps.items()) for x,y in r['sha256'].items())
        frames.append((b,*lr,*ii,k))
    prev=None;record=[];used=Counter();fam=Counter()
    for z in s['bins']:
        l,h,b,I=map(F,[z['lo'],z['hi'],z['source_b'],z['floor']])
        assert (l<=8*B if prev is None else prev==l) and l<h and b<=B and h<=F(1,2)
        assert l>=8*b
        prev=h;pf=H/z['proof'];rc=H/z['replay'];c=get(pf);r=get(rc)
        assert sha(pf)==z['dual_sha']==r['dual_sha'] and sha(rc)==z['replay_sha']
        assert [F(c[k]) for k in ('lo','hi','b','minimum_cut_cost')]==[l,h,b,I]
        assert c['columns']==r['columns'] and len(c['columns'])==410 and max(map(F,c['columns']))==F(z['maximum'])<0
        assert all(F(w)>0 for _,w in c['active_rows'])
        lab=max(global_floors,key=lambda p:p[1]);floor=lab[1];usedpath=[lab[2]]
        while floor<I:
            candidates=[(v,k) for bb,ll,hh,u,v,k in frames if bb<=B and ll<=l and h<=hh and u<=floor<v]
            assert candidates,(l,h,I,floor)
            floor,k=max(candidates);usedpath.append(k);proofset.add(k)
        active=Counter(p[0].split('_')[0] for p,w in c['active_rows']);fam.update(active);used[str(I)]+=1
        for p,w in c['active_rows']:
            key=p[0]
            if key.startswith('LIFT4_'):
                anchors=get(D/'dependencies/c4_master/anchors'/(key[6:]+'.json'))
                assert F(anchors['b'])<=B and F(anchors['lo'])<=l<h<=F(anchors['hi']) and F(anchors['I'])<=floor
            if key=='HC':assert h/2>=4*b and F(p[2])>0
        record.append(dict(interval=[l,h],portfolio_b=b,floor_required=I,available=floor,premises=usedpath,active=active))
    assert prev==F(1,2) and len(record)==24 and s['comparisons']==9840
    emit('slab191_chain.json',dict(sha=sha(D/'FREEZE.json'),files=len(s['files']),dependencies=len(deps),intervals=record,counts=used,physical_families=fam,supplied_density_receipts=sorted(proofset),comparisons=9840))
    print(len(record),len(proofset))
if __name__=='__main__':main()

