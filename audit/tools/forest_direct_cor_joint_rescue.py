"""Try reuse of nearby archived joint inequalities at unresolved legacy cells."""
from collections import Counter
import json,sys,time,heapq
from functools import lru_cache
from forest_direct_cor_trees import BASE,F,cuts,cheap,bind
from forest_joint_panels import joint_events,fields,energy,candidate as plain
from forest_shared_search import candidate as shared
from forest_efficiency_worker import bind

@lru_cache(maxsize=1)
def catalogue():
    return [([float((a+b)/2) for a,b in box],e,ev) for e,box,ev in joint_events()]

@lru_cache(maxsize=1)
def array_index():
    import numpy as np
    return np.array([r[0] for r in catalogue()])*np.array((9.,.3,65.,2.4))

def neighbours(region,count):
    import numpy as np
    center=np.array([float((a+b)/2) for a,b in region])*np.array((9.,.3,65.,2.4))
    dist=np.sum((array_index()-center)**2,axis=1)
    ids=np.argpartition(dist,count-1)[:count]
    return [catalogue()[i] for i in sorted(ids,key=lambda i:(dist[i],catalogue()[i][1]))]

def attempt(region,limit):
    data=fields(region)
    if not data:return
    stats=Counter()
    for _,eid,ev in neighbours(region,limit):
        j,h=map(F,ev['ceilings'])
        for scale in [F(1),F(101,100),F(21,20)]:
            if not energy(data,j*scale,h*scale):continue
            w=ev|{'ceilings':[j*scale,h*scale]}
            rec=plain(region,w,7)
            if not rec:rec=shared(region,w,7,[0,1,2])
            stats['attempts']+=1
            if rec:return eid,rec,stats
    return None,None,stats
def pilot():
    src=json.loads((BASE/'build/forest-direct-cor-tree-obstacles.json').read_bytes())
    for r in src:
        if r['higher_tree']:continue
        region=tuple(tuple(map(F,ab)) for ab in r['first_residual'])
        start=time.monotonic()
        e,rec,hist=attempt(region,4)
        print(r['event'],e,bool(rec),hist,round(time.monotonic()-start,2),flush=True)
        if rec:(BASE/'build'/('forest-direct-cor-reused-'+str(r['event'])+'.json')).write_text(json.dumps(dict(event=r['event'],from_archive=e,record=rec),default=str,separators=(',',':'))+'\n',encoding='utf-8')
if __name__=='__main__':bind(int(sys.argv[1]));pilot()
