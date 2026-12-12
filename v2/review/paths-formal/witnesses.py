#!/usr/bin/env python3
"""Second reading of all interval witnesses against the printed formulas.

python -I -S -B witnesses.py /path/to/formal/src /path/to/check_residual.py
"""
from fractions import Fraction as Q
from pathlib import Path
import re, json, hashlib, sys, importlib.util
if not __debug__:raise RuntimeError('Assertions required')
src=Path(sys.argv[1])/'Paths'
resident=Path(sys.argv[2])
assert hashlib.sha256(resident.read_bytes()).hexdigest()=='617604001825e75bbc3ffc028973bbdd2fd8bfc5797040770cdea1affb871f14'
spec=importlib.util.spec_from_file_location('moment_test',resident)
printed=importlib.util.module_from_spec(spec)
spec.loader.exec_module(printed)
def read(file):
    s=(src/file).read_text(encoding="utf-8-sig")
    out={}
    for tag,raw in re.findall(r'private def witness_(\w+) : Witness :=\s*⟨([^⟩]+)⟩',s):
        v=[int(x,0)+1 for x in re.findall(r'0x[0-9a-f]+|\d+',raw)]
        out[tag]=v[0],v[1:-1]
    return out
def values(t,second):
    v=printed.polynomial(t,second)
    d=dict(zip(('excess','gain','height','monotone','pivot','minor2','minor3'),v,strict=True))
    d['regular']=(t+1)*t*(t+3)**2-(t*t+3*t+1)**2
    return d
def audit(file,second,d,l,h):
    s=read(file)
    first=Q(l,d);last=Q(h,d)
    dest={}
    assert len(s)==(3 if second else 8)
    grid=[values((first+j*last)/(1+j),second) for j in range(120)]
    end=values(last,second)
    for name,(scale,coef)in s.items():
        n=len(coef)-1
        assert min(coef)>0 and scale>0
        data=[row[name]*(1+j)**n for j,row in enumerate(grid)]
        expected=printed.interpolate(data[:n+1])
        actual=[Q(i*(h-l)**n,scale)for i in coef]
        assert expected==actual,(file,name,n,expected[0]/actual[0])
        assert actual[-1]==end[name]
        for j,y in enumerate(data):
            assert y==sum(c*j**k for k,c in enumerate(actual)),(file,name,j)
        dest[name]=dict(degree=n,positive_terms=n+1,min_integer=str(min(coef)),
          coefficient_digest=hashlib.sha256(str(expected).encode()).hexdigest())
    return dest
a=audit("Wide.lean",False,100,61,200)
b=audit("Short.lean",True,200,122,313)
print(json.dumps(dict(wide=a,short=b,positive_terms=sum(x['positive_terms']for d in(a,b)for x in d.values()),
                      low=printed.low(),cubic=printed.cubic()),indent=2))

