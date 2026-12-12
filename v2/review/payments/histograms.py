#!/usr/bin/env python3
"""All 410*40320 orders, independently rebuilt without a generation script.
python -I -S -B histograms.py <formal/src>
"""
from pathlib import Path
from itertools import permutations
from collections import Counter
import re, json, hashlib, sys

if not __debug__: raise RuntimeError("Enable assertion checking")
src=Path(sys.argv[1])
def read(k):return (src/k).read_text(encoding="utf-8-sig")
def dig(b):return hashlib.sha256(b).hexdigest()
raw=re.search(r'book8 : Book := ⟨410,0x([0-9a-fA-F]+)',read('HostData/EightBase.lean'))[1]
book=int(raw,16)
codes=[int(k)for k in re.search(r'def keys : Array ℕ :=\s*#\[([^]]+)\]', read('Price/Runs.lean'))[1].split(',')]
assert len(codes)==45 and len(set(codes[:7]))==7 and len(set(codes[7:]))==38
four={q:i for i,q in enumerate(codes[:7])}
six={q:i for i,q in enumerate(codes[7:],7)}
def expanded(g):
    counts=[Counter()for q in codes]
    adj=[[g>>(8*i+j)&1 for j in range(8)]for i in range(8)]
    assert not g>>64
    for i in range(8):
        assert not adj[i][i]
        for j in range(i):
            assert adj[i][j]==adj[j][i]
            assert not any(adj[i][j]and adj[i][k]and adj[j][k] for k in range(j))
    # Enumerate all eight positions directly. Read root columns and
    # free pairs from the actual adjacency matrix at these positions.
    for a,b,c,d,e,f,h,j in permutations(range(8)):
        p,q,r,s=adj[a],adj[b],adj[c],adj[d]
        prefix=(p[b]<<5)|(p[c]<<3)|(q[c]<<4)|p[d]|(q[d]<<1)|(r[d]<<2)
        ce=p[e]|(q[e]<<1)|(r[e]<<2)|(s[e]<<3)
        cf=p[f]|(q[f]<<1)|(r[f]<<2)|(s[f]<<3)
        ab=adj[e][f]
        key=(prefix<<9)|(ce<<5)|cf|(ab<<4)
        l=four.get(prefix)
        u=six.get(key)
        if l is None and u is None:continue
        ch=p[h]|(q[h]<<1)|(r[h]<<2)|(s[h]<<3)
        cj=p[j]|(q[j]<<1)|(r[j]<<2)|(s[j]<<3)
        cd=adj[h][j]
        if l is not None: counts[l][ce|(cf<<6)|(ch<<12)|(cj<<18)|(ab<<24)|(cd<<25)]+=1
        if u is not None:
            ch|=adj[e][h]<<4|adj[f][h]<<5
            cj|=adj[e][j]<<4|adj[f][j]<<5
            counts[u][ch|(cj<<6)|(cd<<24)]+=1
    return counts

def trays(b):
    pos=0
    for k in range(45):
        n=int.from_bytes(b[pos:pos+2],'little')
        pos+=2
        item=Counter()
        for _ in range(n):
            line=int.from_bytes(b[pos:pos+6],'little')
            pos+=6
            count,key=divmod(line,1<<26)
            assert count>0 and key not in item
            item[key]=count
        yield item
    assert pos==len(b)
def run():
    retained=[0]*45
    runs=[0]*45
    hashes=[]
    assert not book>>(72*410)
    for j in range(410):
        b=(src/f'data/trays/H{j:03}.bin').read_bytes()
        hashes.append(dig(b))
        for k,(a,c) in enumerate(zip(expanded((book>>(72*j))%(1<<72)),trays(b),strict=True)):
            assert a==c,(j,k)
            retained[k]+=sum(a.values())
            runs[k]+=len(a)
    print(json.dumps(dict(hosts=410,permutations=410*40320,
         matched4=sum(retained[:7]),matched6=sum(retained[7:]),
         runs4=sum(runs[:7]),runs6=sum(runs[7:]),totals=retained,counts=runs,
         files_sha256=hashes),indent=1))
if __name__=='__main__': run()
