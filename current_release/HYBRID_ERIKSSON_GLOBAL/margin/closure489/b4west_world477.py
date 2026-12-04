import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_audit import *
def main():
    b=F(477,20000);D=H/'ENTREGA_489/cases_477d20000';seed=D/'snapshot';p=D/'FREEZE.json';r=get(p)
    assert sha(p)=='64e639a0632a0acfce947a174ab59036b72ea7b5076bd8756cd3de5a27d8feb9'
    assert F(r['b'])==b and not r['gaps'] and not r['full_lean']
    assert all(sha(seed/k)==v for k,v in r['hashes'].items())
    sup=[]
    for k in r['hashes']:
        if '/density_band/' in k and k.endswith('.json'):
            v=get(seed/k);t=F(v['T']);a,bb=map(F,v['rho']);ll,hh=map(F,v['cut'])
            assert F(v['second']['minimum'])>0
            assert v['first']['margin']=='None' and v['first']['counts'].get('proved',0)==0 or F(v['first']['margin'])>0
            assert all(any(name.endswith('/'+x) and dig==y for name,dig in r['hashes'].items()) for x,y in v['sha256'].items())
            if t<=b:sup.append((a,bb,ll,hh,k))
    prior=None;rows=[];num=0;Cfam=Counter();modes=Counter()
    for z in r['covered']:
        l,h,s,I=map(F,[z['lo'],z['hi'],z['s'],z['I']]);assert s<=b and (l<=8*b if prior is None else prior==l) and l<h and 8*s<=l
        prior=h;source=['c2_marked/FloorPrice477D20000.lean'];assert source[0] in r['hashes'];available=F(3962471,100000000)
        while available<I:
            valid=[(y,k) for a,bb,x,y,k in sup if a<=l<h<=bb and x<=available<y];assert valid,(l,h,I,available)
            available,k=max(valid);source.append(k)
        conditional=z['mask'] is not None
        if conditional:
            assert z['mask']==26 and F(z['pivot'])==F(2048,4823) and {i['side'] for i in z['programs']}=={'lo','hi'}
            assert l==F(5683,20000) and h==F(1847,6400)
        else:assert z['pivot'] is None and [c['side'] for c in z['programs']]==['all']
        for d in z['programs']:
            a=get(seed/d['proof']);ct=get(seed/d['replay'])
            assert [F(a[k]) for k in ('b','lo','hi','minimum_cut_cost')]==[s,l,h,I]
            assert r['hashes'][d['proof']]==ct['dual_sha'] and ct['columns']==a['columns'] and ct['differences']==0
            assert len(ct['columns'])==410 and max(map(F,ct['columns']))==F(d['maximum'])<0
            assert all(F(w)>0 for k,w in a['active_rows']) and d['terms']==len(a['active_rows'])
            cond=[k[0] for k,w in a['active_rows'] if k[0].startswith(('OB4','B4S','LIFT4','LR4'))]
            if conditional:
                side=d['side'];jr='2' if side=='hi' else '3'
                assert cond==['B4S_26_2048d4823_'+side+'_'+jr]
                assert sha(seed/d['replay'])==get(HERE/'b4west_exact.json')[side]['second_sha']
            else:assert not cond,cond
            Cfam.update(k[0].split('_')[0] for k,w in a['active_rows'])
            num+=1
        modes[str(I)]+=1;rows.append(dict(lo=l,hi=h,certified_threshold=s,required=I,premises=source,actual=available,dual_count=len(z['programs'])))
    assert prior==F(1,2) and len(rows)==r['intervals']==32 and num==r['programs']==33 and 410*num==r['prices']
    emit('b4west_477_chain.json',dict(sha=sha(p),hashes=len(r['hashes']),slabs=rows,floors=modes,rows=Cfam,verified_prices=410*num))
    print(len(rows),num,len(r['hashes']))
if __name__=='__main__':main()

