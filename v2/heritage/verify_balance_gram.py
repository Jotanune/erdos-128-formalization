"""Audit the recorded transitive closure of the seven-position Gram theorem.

Usage after replaying Balance.Gram.Main from source with the distribution build.
    python -B verify_balance_gram.py --formal path/to/formal > checked.json
A receipt audit is complementary to a clean Lean compilation.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import os
import struct
from collections import Counter
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"

if not __debug__:
    raise SystemExit('Run without -O')
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--formal', type=Path, default=Path(__file__).resolve().parents[1]/'formal')
args.add_argument('--reference', type=Path, help='optional original compressed archive, read as data only')
opt = args.parse_args()
root = opt.formal.resolve()
src = root/'src'
saved = {}
version = 'Lean (version 4.21.0, x86_64-unknown-linux-gnu, commit 6741444a63ee, Release)'
names = {'propext', 'Classical.choice', 'Quot.sound', 'Lean.ofReduceBool'}
data_files, own, lit, native, inherited = {}, {}, {}, {}, []


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def visit(name):
    if name in saved:
        return saved[name]
    rel = Path(*name.split('.'))
    lean = src/rel.with_suffix('.lean')
    if not lean.exists():
        assert name.split('.')[0] in ('Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop', 'Qq')
        return version
    note = json.loads((root/'receipts'/(name+'.json')).read_bytes())
    raw = lean.read_text(encoding='utf-8-sig')
    deps = {m: visit(m) for m in re.findall(r'^(?:public )?import +([\w.]+)', raw, re.M)}
    data = {x: sha(src/x) for x in re.findall(r'(?<!\w)\w+%\s+"(data/[\w/.-]+)"', raw)}
    key = hashlib.sha256(json.dumps([version, sha(lean), deps, data], sort_keys=True).encode()).hexdigest()
    assert note['key'] == key and note['module'] == name and note['version'] == version, name
    assert note['dependencies'] == deps and note['inputs'] == data and note['source'] == sha(lean)
    assert note['object'] == sha(root/'obj'/rel.with_suffix('.olean')), name
    assert note['threads'] == 1 and 0 < note['seconds'] <= 60 and note['ok'] and note['exit'] == 0
    assert 'sorryAx' not in note['output'] and 'declaration uses' not in note['output']
    reported = re.findall(r"'[\w.₀-₉']+' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",
                          note['output'])
    ax = {a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', note['output'])
          for a in group.split(',') if a.strip()}
    assert ax == set(note['axioms']) and ax <= names
    calls = len(re.findall(r'\bnative_decide\b', raw))
    if name.startswith('Balance.Gram.'):
        assert not re.search(r'\b(sorry|axiom|admit|sorryAx|unsafe|run_tac)\b', raw), name
        own[name] = {k: note[k] for k in ('source', 'object', 'key', 'seconds', 'axioms')}
        data_files.update(data)
        if reported:
            lit[name] = reported
        if calls:
            native[name] = calls
    elif calls:
        inherited.append(name)
    saved[name] = key
    return key



import ast
from itertools import permutations, combinations
from math import factorial

def signed(buf):
    for (a,) in struct.iter_unpack('<Q',buf):
        yield -(a//2)-1 if a%2 else a//2

def payloads():
    gen=(root/'emit_balance_gram.py').read_text('utf8')
    coords=ast.literal_eval(gen.split('COORDINATES=',1)[1].split('\ndef triangle(',1)[0].strip())
    assert len(coords)==18
    D=src/'data/balance'
    g=json.loads((D/'gram.json').read_bytes())
    assert len(g['blocks'])==18 and len(g['costs'])==107 and g['scale']==36*10**14
    labels={}
    dims=[]
    for i,((r,head,order),b)in enumerate(zip(coords,g['blocks'])):
        raw=(D/f'gram/block{i+1:02}.bin').read_bytes()
        n,mask,u=struct.unpack_from('<HHH',raw)
        k=(7-r)//2
        assert r in (1,3,5) and n==b['n'] and b['roots']==r and mask==head and b['id']==i+1
        assert u==1<<(r*k+(k*(k-1))//2)
        assert sorted(order)==list(range(n))
        tags=raw[6:6+u]
        assert set(tags)==set(range(n))
        tail=list(signed(raw[6+u:]))
        m=tail[:n*n]
        f=tail[n*n:]
        assert f==[row[j]for j in order for row in b['factors']] and len(f)==n*n
        assert m==[b['matrix'][j][l]for j in order for l in order]
        for j in range(n):
            for l in range(n):
                assert m[j*n+l]==sum(f[j*n+k]*f[l*n+k]for k in range(n))
        labels[r,mask]=(i+1,n,tags,m,order)
        dims.append(n)
    out=list(signed((D/'gram/costs.bin').read_bytes()))
    assert out==g['costs']
    return labels,dims,out

def edge(code,i,j):
    return (code>>(8*i+j))&1

def pack(code,R,W):
    bits=[edge(code,i,j) for j in W for i in R]
    for j in range(len(W)):
        bits.extend(edge(code,i,W[j])for i in W[:j])
    return sum(int(x)<<b for b,x in enumerate(bits))

def terms(code,labels):
    # Choose the left wing as a subset. Its complement gives the other
    # wing. Verify the orbit invariance of all legal masks separately.
    H=Counter()
    cost=0
    for r in (1,3,5):
        k=(7-r)//2
        multiplicity=factorial(k)**2
        for R in permutations(range(7),r):
            key=r,pack(code,(),R)
            if key not in labels:continue
            u,n,tags,m,v=labels[key]
            rest=tuple(j for j in range(7)if j not in R)
            for L in combinations(rest,k):
                T=tuple(j for j in rest if j not in L)
                i,j=tags[pack(code,R,L)],tags[pack(code,R,T)]
                H[u,v[i]+1,v[j]+1]+=1
                cost+=m[n*i+j]*multiplicity
    assert all(H[u,j,i]==x for (u,i,j),x in H.items())
    return cost,H

def orbit_check(labels):
    sizes=0
    for (r,root),(u,n,tags,m,order) in labels.items():
        k=(7-r)//2
        R=tuple(range(r))
        W=tuple(range(r,r+k))
        grouped={}
        for mask,i in enumerate(tags):
            h=root|(mask<<(r*(r-1)//2))
            code=0
            for b,(a,c) in enumerate([(a,c)for c in R for a in range(c)]+
                     [(a,c)for c in W for a in R]+[(a,c)for c in W for a in W if a<c]):
                if h>>b&1:code|=1<<(8*a+c)|1<<(8*c+a)
            if any(edge(code,a,b)*edge(code,b,c)*edge(code,a,c)
                    for a,b,c in combinations(R+W,3)):continue
            sizes+=1
            images={pack(code,R,X)for X in permutations(W)}
            assert mask in images and {tags[x]for x in images}=={i}
            assert grouped.setdefault(i,images)==images
        assert len(grouped)==n
    return sizes


def check_sums():
    tags,dims,values=payloads()
    masks=orbit_check(tags)
    plain=(src/'HostData/Plain7.lean').read_text('utf8')
    word=int(re.search(r'def book7 : Book := ⟨107,(0x[0-9a-fA-F]+)',plain)[1],16)
    codes=[(word>>(72*i))&((1<<72)-1)for i in range(107)]
    assert len(set(codes))==107
    rows={}
    entries=0
    for local in range(107):
        original=local+1
        x,H=terms(codes[local],tags)
        assert values[local]==x,(original,local,x,values[local])
        entries+=len(H)
        for (u,i,j),n in H.items():
            if i<=j:rows[original,u,i,j]=n
    assert len(rows)==14407 and entries==28028
    canon=(''.join(' '.join(map(str,(*k,rows[k])))+'\n' for k in sorted(rows))).encode('ascii')
    rec={'blocks':len(dims),'columns':sum(dims),'masks':masks,'entries':sum(d*d for d in dims),
         'scalar_multiplications':sum(d**3 for d in dims),'hosts':len(codes),
         'ordered_permutations':len(codes)*factorial(7),'nonzero_ordered':entries,
         'nonzero_upper_triangle':len(rows),'normalized_products_sha256':hashlib.sha256(canon).hexdigest(),
         'reference_text_compared':False}
    if opt.reference:
        import tarfile
        digest=sha(opt.reference)
        assert digest=='acfe0d1b33f36e5b173a74eef6208f5ed77fb99c698b73be2f0b9dd2b4cc6e22'
        with tarfile.open(opt.reference,'r:gz')as a:
            text=a.extractfile('anc_all/F_edges2__n7_sdp_products.txt').read()
        observed=[list(map(int,l.split()))for l in text.decode('ascii').splitlines()if l.strip()]
        assert len(observed)==len(rows)
        reference={tuple(row[:4]):row[4]for row in observed}
        assert len(reference)==len(rows)
        # Compare whole host profiles with every unlisted cell equal to zero.
        # Derive the ordering from the tables themselves, up to multiplicity.
        def by_host(t):
            records=[[] for _ in codes]
            for (host,u,i,j),w in t.items():
                assert 1<=host<=len(codes) and w>0
                records[host-1].append((u,i,j,w))
            return Counter(tuple(sorted(c))for c in records)
        assert by_host(reference)==by_host(rows)
        source=(''.join(' '.join(map(str,(*k,reference[k])))+'\n'
                        for k in sorted(reference))).encode('ascii')
        rec.update(reference_text_compared=True,reference_sha256=digest,
                   normalized_reference_sha256=hashlib.sha256(source).hexdigest(),
                   distinct_profiles=len(by_host(rows)),
                   text_sha256=hashlib.sha256(text).hexdigest())
    return rec

result=visit('Balance.Gram.Main')
for path in ('data/balance/gram.json','HostData/Plain7.lean'):
    data_files[path]=sha(src/path)
summary=check_sums()
print(json.dumps({'version':version,'root':result,'modules':len(saved),
    'own':own,'axiom_reports':lit,'compiled_checks':native,
    'other_modules_containing_native_decide':sorted(inherited),
    'data':data_files,'generator':sha(root/'emit_balance_gram.py'),
    'arithmetic':summary},sort_keys=True,ensure_ascii=False,indent=2))

