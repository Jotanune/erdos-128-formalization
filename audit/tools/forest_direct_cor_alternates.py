"""Compress clipped trees by using plain rational witnesses where those already suffice."""
import json,sys,time
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from collections import Counter
from forest_direct_cor_trees import BASE,OUT,bind,cuts,cheap,rectangular,panel
ALT=BASE/'build/forest-direct-cor-tree-alternates'
def conversion(g):
    if not g['tokens']:return g
    stack=[]
    for t in g['tokens']:
        if t.startswith('s'):
            right=stack.pop();left=stack.pop()
            stack.append((int(t[1:]),left,right))
        else:stack.append(t)
    assert len(stack)==1
    def rewrite(tr,box):
        b=cheap(box)
        if isinstance(tr,str):
            if tr.startswith('c:'):
                r=rectangular(b)
                if r:
                    yield panel('p',b,r)
                    return
            yield tr;return
        axis,l,r=tr
        a,c=cuts(b,axis)
        yield from rewrite(l,a);yield from rewrite(r,c);yield 's'+str(axis)
    return g|{'tokens':list(rewrite(stack[0],tuple(tuple(map(F,ab)) for ab in g['box'])))}
def prep(path):
    out=ALT/path.name
    raw=path.read_bytes();pin=sha256(raw).hexdigest()
    if out.exists():
        assert json.loads(out.read_bytes())['original']==pin
        return
    d=json.loads(raw)
    out.write_bytes((json.dumps(dict(original=pin,groups=[conversion(r) for r in d['groups']]),separators=(',',':'))+'\n').encode())
if __name__=='__main__':
    bind(int(sys.argv[1]));ALT.mkdir(exist_ok=True)
    for p in sorted(OUT.glob('*.json')):
        prep(p)
    print(len(list(ALT.glob('*.json'))))
