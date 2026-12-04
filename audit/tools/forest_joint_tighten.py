"""Intersect necessary minimum-cut inequalities before testing a site-moment row."""
from fractions import Fraction as F
from forest_joint_panels import I, T, LOW
from forest_guard_boxes import psi

P0=F(2486,20000)
P1=F(3197,20000)
DELTA=F(1,42)
TILTED=(2*P1-DELTA**2/2)/(2*(1-DELTA**2))

def contract(b):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=b
    xlo=xl*(1-xl);xhi=xh*(1-xh)
    j=4*LOW*(1-xh)**2
    h=min(I,I+psi(xh)-LOW)
    bottom=min((1-z)*j+z*h for z in (zl,zh))
    cost=max(il,LOW+bottom-psi(xl))
    upper=TILTED if F(1,25)/(1-DELTA)**2<cost else P1
    price=(max(cost,P0-xhi*lh),min(ih,upper-xlo*ll))
    cross=(max(ll,(P0-ih)/xhi),min(lh,(upper-il)/xlo))
    return (b[0],b[1],price,cross)

def viable(b):
    return all(a<=c for a,c in b)

def sample():
    import collections,json
    from forest_joint_panels import BASE, fields,energy,joint_events
    from forest_shared_search import candidate
    from forest_direct_cor_trees import terminal
    failed={e for p in (BASE/'build/forest-shared-blocks').glob('*.json')
              for d in [json.loads(p.read_bytes())] for e in set(d['inspected'])-{r['event'] for r in d['rows']}}
    stats=collections.Counter();results=[]
    for e,b,ev in [r for r in joint_events() if r[0] in failed][::max(1,len(failed)//90)]:
        base=energy(fields(b),*map(F,ev['ceilings']))
        c=contract(b);stats['sample']+=1
        if not base:stats['energy_failed_before']+=1
        if not viable(c):code='empty'
        elif terminal(c):code='direct'
        elif candidate(c,ev,10,[0,1,2]):code='joint'
        else:code='miss_energy' if not energy(fields(c),*map(F,ev['ceilings'])) else 'miss_degree'
        stats[code]+=1;results.append((e,code))
    print(stats)
    return dict(counts=dict(stats),sample=results)
if __name__=="__main__":
    import json
    from forest_joint_panels import BASE
    from forest_efficiency_worker import bind
    bind(14)
    d=sample()
    (BASE/'build/math-drafts/joint-contraction-test.json').write_text(json.dumps(d),encoding='utf-8')
