from refresh import cert,geometry
from direct_test import *
from forest_neighbour_boxes import field
from forest_neighbour_tables import compact
from functools import lru_cache
import sys,time
def box(s):
    v=list(map(F,s.split(',')));assert len(v)==8
    return tuple(zip(v[::2],v[1::2]))
def forest(raw):
    stack=[]
    for token in raw.split('|'):
        if token.startswith('s'):
            right=stack.pop();left=stack.pop();stack.append((int(token[1:]),left,right))
        else:stack.append(token.split(':')[0])
    assert len(stack)==1;return stack[0]
def clip(b):
    (xl,xh),z,(il,ih),(ll,lh)=b
    return b[:3]+((max(ll,(F(1243,10000)-ih)/(xh*(1-xh))),min(lh,(F(3197,20000)-il)/(xl*(1-xl)))),)
def outer(b,t):
    (xl,xh),(zl,zh),(il,ih),(ll,_) = b
    low=4*t*(1-xh)**2;other=min(I,I+psi(xh)-t);high=min(I,I+psi(xl)-t)
    corner=min((1-z)*low+z*other for z in (zl,zh));cost=max(il,t+corner-psi(xl))
    z=F(1,42);price=(F(3197,10000)-z*z/2)/(2*(1-z*z)) if F(1,25)/(1-z)**2<cost else F(3197,20000)
    assert 0<=t and F(1,3)<=xl<=xh<=F(1,2) and 0<=zl<=zh<=1 and ih<=I and ll>=0
    return high<low or ih<cost or price<cost+xl*(1-xl)*ll
def pure(b,t):
    (xl,xh),z,_,_=b
    r,s=extent(tuple(itertools.chain.from_iterable(b)),t);lo,hi=r/2,s/2
    return hi-4*t+(4*T+hi)**2/(1+4*t)<r*r and xh*(1-xh)*hi<t
def neighbour(b,t):
    row=field(b,budget=True,threshold_band=(t,T))
    return list(compact(row[1])) if row and row[0] in (1,3) else None
def iterate(tree,b,t,counters,fail,path,out):
    b=clip(b)
    if type(tree)==tuple:
        axis,l,r=tree;a,h=b[axis];m=(a+h)/2
        e1=iterate(l,b[:axis]+((a,m),)+b[axis+1:],t,counters,fail,path+'0',out)
        e2=iterate(r,b[:axis]+((m,h),)+b[axis+1:],t,counters,fail,path+'1',out)
        return e1 and e2
    if tree=='p':w=cert.witness(b);ok=w is not None
    elif tree=='n':w=neighbour(b,t);ok=w is not None
    elif tree=='o':w=None;ok=outer(b,t)
    else:raise ValueError(tree)
    counters[(tree,bool(ok))]+=1
    if ok:out[path]=dict(rule=tree,box=b,witness=w)
    else:fail.append(dict(path=path,rule=tree,box=b))
    return ok
def main(key):
    t=bands[key];geometry.LOW=t;cert.LOW=t
    st=time.monotonic();text=read(src/'Main_ForestDirectCorTreeSmallRoot_000.lean')
    tape=re.search(r'def tape : String:="([^"]+)"',text)[1];groups=tape.split('#');results=[]
    hits=[];cn=Counter();fail=[];collected={}
    for i,rec in enumerate(groups):
        raw,ops=rec.split('@');results.append(iterate(forest(ops),box(raw),t,cn,fail,str(i)+':',collected))
    slots=re.search(r'def lowerSlots : String := "([^"]+)"',read(src/'Main_ForestArchiveLower.lean'))[1].split('#')
    for j,item in enumerate(slots):
        tag,*a=item.split('@')
        if tag=='_':continue
        if tag=='c':ok=results[int(a[0])]
        else:
            b=box(a[0])
            if tag=='o':w=None;ok=outer(b,t)
            elif tag=='p':w=None;ok=pure(b,t)
            elif tag=='n':w=neighbour(b,t);ok=w is not None
            else:raise ValueError(tag)
            if ok:collected['event:'+str(197772+j)]=dict(rule=tag,box=b,witness=w)
            else:fail.append(dict(path='event:'+str(197772+j),rule=tag,box=b))
        hits.append((197772+j,ok))
    assert len(hits)==189
    out=dict(threshold=t,covered=sum(x[1] for x in hits),original_leaves=len(hits),clip_tree_success=sum(results),used_clip_trees=len(results),token_counts={str(k):v for k,v in cn.items()},failed_inputs=fail,failed_events=[i for i,ok in hits if not ok],seconds=round(time.monotonic()-st,3))
    (here/f'lower_{key}.json').write_text(json.dumps(out,default=str,indent=2))
    if key in ['30','24','floor']:(here/f'lower_witnesses_{key}.json').write_text(json.dumps(collected,default=str,separators=(',',':')))
    print(key,out['covered'],out['clip_tree_success'],out['seconds'],flush=True)
if __name__=='__main__':main(sys.argv[1])

