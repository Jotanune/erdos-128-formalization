"""Forget colors, sample six of eight vertices, and retain the other pair's edge indicator."""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[var]='1'
import sys,pickle,json,gzip,itertools
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from collections import Counter
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent.parent
ARCH=PROJECT/'agent_489_boxes'
sys.path.insert(0,str(HERE.parent/'sources'/'second'/'verify'))
from verify_zero_float import gen_tf_graphs_up_to
def read(p):return json.loads(Path(p).read_bytes())
def save(n,d): (HERE/n).write_text(json.dumps(d,default=str,separators=(',',':')),encoding='utf-8')
def lpkl(p):
    with gzip.open(p) as f:return pickle.load(f)
def table():
    graphs=gen_tf_graphs_up_to(8)
    pairs=list(itertools.combinations(range(6),2))
    per=np.array(list(itertools.permutations(range(6)))).T
    lut={}
    masks=[]
    for i,adj in enumerate(graphs[6][1]):
        A=np.array(adj); keys=sum((A[per[a],per[b]]<<k) for k,(a,b) in enumerate(pairs));masks.append(int(keys[0]))
        for code in set(keys.tolist()):
            assert code not in lut
            lut[code]=i
    g8=[sum((adj[a][b]<<i) for i,(a,b) in enumerate(itertools.combinations(range(8),2))) for adj in graphs[8][1]]
    colgraphs=lpkl(ARCH/'round3_base.pkl.gz')['graphs']
    color_masks=[sum(((adj[a]>>b)&1)<<i for i,(a,b) in enumerate(pairs)) for adj,_ in colgraphs]
    index=[lut[mask] for mask in color_masks]
    counts=[];edgecounts=[]
    for adj in graphs[8][1]:
        t=[0]*38;e=[0]*38
        for a,b in itertools.combinations(range(8),2):
            s=[i for i in range(8) if i not in (a,b)]
            k=lut[sum(adj[s[i]][s[j]]<<v for v,(i,j) in enumerate(pairs))]
            t[k]+=1;e[k]+=adj[a][b]
        counts.append(t);edgecounts.append(e)
    g38=[F(mask.bit_count(),15) for mask in masks]
    for mask,row,e in zip(g8,counts,edgecounts):
        assert sum(row)==28 and sum(e)==mask.bit_count() and sum(p*q for p,q in zip(g38,row))==sum(e)
    save('bridge_tables.json',dict(color_to_plain=index,color_masks=color_masks,graph6_masks=masks,graph8_masks=g8,counts=counts,edges=edgecounts,den=28))
    own=lpkl(ARCH/'round3_features.pkl.gz')['owner'].tolist()
    pend=read(ARCH/'pending_123.json');cases=read(ARCH/'round4_cases.json');atoms={x['parent']:x['box'] for x in read(ARCH/'round2_atoms_6.json')}
    adv={}
    for name in read(HERE.parent/'regional'/'adversaries.json'):
        d=read(ARCH/name);key=d['id']; c=d.get('C')
        box=cases[key]['box'] if name.startswith('round4') else atoms[key] if '.' in key else pend[int(key)][0]
        (xl,xh),z,(il,ih),(ll,lh)=[[F(v) for v in pair] for pair in box]
        xh=min(xh,F(4339,10000));il=max(il,F(411,10000))
        cl,cu=xl*(1-xl)*ll,xh*(1-xh)*lh
        if c:cl=max(cl,F(c[0]));cu=min(cu,F(c[1]))
        lo=max(2*(il+cl),F(302,1000));hi=min(2*(ih+cu),F(3197,10000))
        nums=d['lambda_num']; den=d['den']; n=[0]*38
        assert sum(nums)==den and min(nums)>=0
        for o,w in zip(own,nums):n[index[o]]+=w
        assert sum(n)==den and len(nums)==len(own)
        adv[name]=dict(box=box,c_override=c,density=[lo,hi],p6=[F(v,den) for v in n],density_at_p=sum(a*b for a,b in zip(n,g38))/den)
    save('bridge_adversaries.json',adv)
    print('colored map',len(index),'six-types',len(g38),'target laws',len(adv),flush=True)
if __name__=='__main__':table()

