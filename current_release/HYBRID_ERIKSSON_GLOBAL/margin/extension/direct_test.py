"""Inspect the actual frozen buffers, including every row of the large uncorrelated direct cohort.
Test necessary scalar guards; a failed guard refutes reuse of that witness only.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]='1'
from pathlib import Path
import json,re,hashlib,itertools
from fractions import Fraction as F
from collections import Counter
here=Path(__file__).resolve().parent
suite=here.parents[2]/'arxiv_suite_v2';src=suite/'lean_suite'
T=F(49,2000);old=T-F(1,2**40);I=F(2,47)
bands={'40':old,'39':T-F(1,2**39),'36':T-F(1,2**36),'30':T-F(1,2**30),'24':T-F(1,2**24),'20':T-F(1,2**20),'18':T-F(1,2**18),'floor':F(4899,200000)}
def psi(x):return F(3,2)*x*x-F(5,4)*x+F(9,32) if x<=F(3,8) else x*(F(1,2)-x)/2
def extent(box,t):
    xl,xh,zl,zh,*_=box; yl=(1-xh)**2;yh=(1-xl)**2
    fl=4*t*yl;other=min(I,I+psi(xh)-T);jh=4*T*yh;high=min(I,I+psi(xl)-t)
    a=min((1-z)*fl+z*other for z in (zl,zh));b=max((1-z)*jh+z*high for z in (zl,zh))
    return 2*max(4*t,a/yh),2*b/yl
def read(p):return p.read_text(encoding='utf-8')
def parsed():
    groups=re.findall(r' (?:directRows|directBook) SparseHalfSuite\.(\w+)\.(?:rows|table) ',read(src/'Main_ForestArchiveUpperDirect068_000.lean'))
    assert len(groups)==68
    for name in groups:
        txt=read(src/('Main_Forest'+name+'.lean'))
        if 'Packed' in name:
            rows=re.search(r'def table : String := "([^"]+)"',txt)[1].split('|')
            for j,row in enumerate(rows):
                box,base,other,m,n=row.split(';')
                yield name,j,tuple(map(F,box.split(','))),list(map(F,base.split(',')[:2])),F(other.split(',')[7])
        else:
            assert name=='DirectAudit002_00'
            j=0
            for line in txt.splitlines():
                if '⟨⟨' not in line:continue
                q=[F(x) for x in re.findall(r'\((-?\d+(?:/\d+)?)\)',line)]
                assert len(q)==42,(len(q),line[:90]);yield name,j,tuple(q[:8]),q[8:10],q[31];j+=1
def check():
    stats={k:dict(pinned=0,bad_rlo=0,bad_rhi=0,bad_either=0,worst_rlo=None,worst_rhi=None,first_r=None) for k in bands}
    rows=0;worst={k:None for k in bands};first=None
    for name,j,box,(rl,rh),target in parsed():
        rows+=1
        if not first:first=dict(module=name,index=j,box=list(map(str,box)),stored_floor=str(rl),stored_roof=str(rh),stored_target=str(target))
        assert target==old
        for key,t in bands.items():
            n,m=extent(box,t);low=n-rl;high=rh-m
            record=stats[key];record['pinned']+=target>t;record['bad_rlo']+=low<0;record['bad_rhi']+=high<0
            record['bad_either']+=min(low,high)<0
            if min(low,high)<0 and record['first_r'] is None:record['first_r']=[name,j,str(low),str(high)]
            for side,value in [('worst_rlo',low),('worst_rhi',high)]:
                if record[side] is None or value<record[side][0]:record[side]=[value,name,j]
            v=min(low,high)
            if worst[key] is None or v<worst[key][0]:
                worst[key]=[v,dict(module=name,index=j,box=box,rlo=rl,rhi=rh,lo_at_band=n,hi_at_band=m)]
    assert rows==16632 and stats['40']['bad_either']==0 and stats['40']['pinned']==0
    # Lower archive clip tree: only the uncorrelated 'p' test forces all panel guards. A 'c' may use another route.
    tape=re.search(r'def tape : String:="([^"]+)"',read(src/'Main_ForestDirectCorTreeSmallRoot_000.lean'))[1]
    subgroups=tape.split('#');tags=Counter();mandatory=[]
    for j,row in enumerate(subgroups):
        tokens=row.split('@')[1].split('|')
        for q in tokens:
            tag=q.split(':')[0];tags[tag]+=1
            if tag=='p':
                fields=q[2:].split(';')
                assert len(fields)==4 and F(fields[1].split(',')[7])==old
                mandatory.append(j)
    out=dict(direct_packed_and_typed_rows=rows,cohort='ArchiveUpperDirect068_000',member_leaves=18897,cases=stats,first=first,extreme=worst,
             lower_packet=dict(clip_trees=len(subgroups),token_counts=tags,groups_with_mandatory_p=sorted(set(mandatory)),literal_lookup='Main_ForestDirectCorTreeSmallRoot_000.tape'))
    (here/'direct_test.json').write_text(json.dumps(out,default=str,indent=2),encoding='utf-8');print([(k,v['pinned'],v['bad_either']) for k,v in stats.items()]);print(out['lower_packet'])
if __name__=='__main__':check()

