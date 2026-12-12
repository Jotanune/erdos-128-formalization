"""Enumerate the order-six colour refinements, including isolated vertices.

The uncoloured book, encoded position permutations, and every comparison of
two labelled views are independently checked in Lean. Coloured classes
may be repeated, although the enumeration below only needs 307.
"""
from pathlib import Path
from itertools import permutations
import re
import hashlib
import json

root = Path(__file__).resolve().parent / 'src'
dest = root / 'data/colours'
raw = (root/'HostData/Plain6.lean').read_bytes()
if hashlib.sha256(raw).hexdigest() != '7ee05eec5a3518999756c27c6263879b3138f75e603c047f6b00d29c10ba5c22':
    raise ValueError('Different order-six atlas')
book = int(re.search(r'def book6 : Book := ⟨38,(0x[0-9a-f]+)⟩',raw.decode())[1],16)
perm = {n: sorted(permutations(range(n)),key=lambda p:p[::-1]) for n in (3,6)}

def code(p):
    return sum((p[i]<<(11+3*i))+(p.index(i)<<(35+3*i)) for i in range(len(p)))

def colourcode(c):
    return sum(x*3**i for i,x in enumerate(c))

def install(path, data):
    if path.exists() and path.read_bytes()==data:
        return
    path.write_bytes(data)

slots=[0]*(38*729)
representatives=[]
count=0
for j in range(38):
    m=book>>(j*72)
    edges=[(i,k) for i in range(6) for k in range(i) if m>>(8*i+k)&1]
    group=[p for p in perm[6] if all(m>>(8*p[i]+p[k])&1 for i,k in edges)]
    for c in range(729):
        x=[(c//3**i)%3 for i in range(6)]
        if any(x[i]==x[k] for i,k in edges):
            continue
        count+=1
        if slots[729*j+c]:
            continue
        ix=len(representatives)
        representatives.append(729*j+c)
        for p in group:
            inv=tuple(p.index(i) for i in range(6))
            for t in perm[3]:
                y=[t.index(x[inv[i]]) for i in range(6)]
                if any(t[y[p[i]]]!=x[i] for i in range(6)):
                    raise ValueError('wrong action')
                a=729*j+colourcode(y)
                if slots[a] and slots[a]%2048!=ix:
                    raise ValueError('different orbit')
                slots[a]=ix+code(p)+(code(t)<<64)

if len(representatives) != 307 or sum(x!=0 for x in slots)!=count:
    raise ValueError('incomplete witness table')
install(dest/'assign.bin',b''.join(x.to_bytes(16,'little') for x in slots))
lines=['import Colours.Atlas','import Even.Binary','','namespace L128.Colours.Data',
       'open Lean Elab Term L128.Host','open L128.Bound23.Even (wordExpr)',
       'set_option maxHeartbeats 0','set_option maxRecDepth 8192','',
       'elab "orbitData% " f:str : term => do',
       '  let b ← IO.FS.readBinFile f.getString',
       '  unless b.size == 38*729*16 do throwError "Incomplete set of colourings"',
       '  return wordExpr b 0 (38*729) 16 32','',
       'def assign := orbitData% "data/colours/assign.bin"',
       'def representatives : Array ℕ := #[']
for i in range(0,len(representatives),16):
    lines.append('  '+','.join(map(str,representatives[i:i+16]))+(',' if i+16<len(representatives) else ''))
lines.extend([']',''])
vals=[code(p) for p in perm[6]]
lines.append('def sextuples : List ℕ := [')
for i in range(0,len(vals),60):
    lines.append('  '+hex(sum(x<<(60*k) for k,x in enumerate(vals[i:i+60])))+(',' if i+60<len(vals) else ''))
lines+= [']','def positions : List ℕ := sextuples.flatMap fun x=>(List.range 60).map (extract x)',
        'def colours : List ℕ := ['+','.join(str(code(p)) for p in perm[3])+']','',
        'theorem all_orders : complete 6 positions=true := by decide +kernel',
        'theorem all_names : complete 3 colours=true := by decide +kernel',
        'theorem count : representatives.size=307 := by decide +kernel',
        '','end L128.Colours.Data',
        '#print axioms L128.Colours.Data.all_orders','#print axioms L128.Colours.Data.all_names','']
k=next(i for i,s in enumerate(lines) if s.startswith('def assign'))
install(root/'Colours/LoadOrbit.lean',('\n'.join(lines[:k])+'\nend L128.Colours.Data\n').encode('utf-8'))
lines=['import Colours.LoadOrbit','','namespace L128.Colours.Data','open L128.Host',
       'set_option maxHeartbeats 0','set_option maxRecDepth 8192','']+lines[k:]
install(root/'Colours/Orders.lean','\n'.join(lines).encode('utf-8'))
print(json.dumps(dict(raw=len(slots),proper=count,representatives=len(representatives))))
