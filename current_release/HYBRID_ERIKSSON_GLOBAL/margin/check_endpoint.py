"""Independent tree/mask replay, arithmetic volume census and frozen import manifest audit.
The numeric signs inside each registered book are the received Lean proofs using native evaluation.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[v]='1'
import json,re,hashlib,zipfile,sys
from fractions import Fraction as F
from collections import Counter
from math import prod
from pathlib import Path
w=Path(__file__).resolve().parent
suite=w.parent.parent/'arxiv_suite_v2';src=suite/'lean_suite';freeze=suite/'build'/'scientific-freeze'/'verified-extraction-15340'
read=lambda p:json.loads(p.read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
raw=lambda s:(src/(s+'.lean')).read_text(encoding='utf-8')
f=read(w/'ENDPOINT_FREEZE.json')
assert all(sha(w/k)==h for k,h in f['hashes'].items())
T=F(f['threshold']);assert T==F(49,2000)-F(1,2**40)>F(4899,200000) and (1<<7000000)>(1<<40)
# Source-level closure check against the per-file hash of the independently staged scientific release.
manifest=read(freeze/'SCIENTIFIC_MANIFEST.json');mods=manifest['modules'];files=manifest['files']
stack=['Main_ForestArchiveEntire'];dependency=set()
while stack:
    k=stack.pop()
    if k in dependency:continue
    dependency.add(k);spec=mods[k];path=freeze/spec['source'];m=files[spec['source']]
    assert sha(path)==m['sha256']
    local=src/(k+'.lean')
    if local.exists():assert sha(local)==m['sha256']
    assert sha(freeze/spec['object'])==files[spec['object']]['sha256']
    # Imported historical modules may live under the staged object directory.
    binary=src/(k+'.olean')
    if not binary.exists(): binary=freeze/'replay-work-final-lean'/'objects'/(k+'.olean')
    assert sha(binary)==files[spec['object']]['sha256']
    obs={s for line in path.read_text(encoding='utf8').splitlines() if line.startswith('import ') for s in line.split()[1:] if s in mods}
    stack.extend(obs|{x for x in spec['dependencies'] if x in mods})
# Replay event identities from the archived topology, independently traversing exact leaf boxes.
archive=suite/'main_paper'/'en'/'anc'/'forest.zip'
with zipfile.ZipFile(archive) as z:d=json.loads(z.read('forest.json'))
ev=d['events']; assert d['pending']==[] and d['open'] is None
tags=sorted({e['why'] for e in ev if 'why' in e});assert len(tags)==15
tape=re.search(r'def tape : String := "([^"]+)"',raw('Main_ForestArchiveInstance'))[1]
assert tape[::-1]==''.join(str(e['split']) if 'split' in e else chr(97+tags.index(e['why'])) for e in ev)
names=re.findall(r'Historical\.(Mask\w+)\.cover',raw('Main_ForestArchiveEntire'))
assert len(names)==len(set(names))
events=set();totalbooks={}
for name in names:
    s=raw('Main_Forest'+name)
    mask=re.search(r'def addresses := bits "([01]+)"',s)[1]
    inds={i for i,b in enumerate(mask) if b=='1'};assert inds and not inds.intersection(events);events.update(inds)
    totalbooks[name]=len(inds)
lower=re.search(r'def lowerSlots : String := "([^"]+)"',raw('Main_ForestArchiveLower'))[1].split('#')
sl=[i+197772 for i,a in enumerate(lower) if a!='_']
stack=[(0,((F(1,3),F(3,8)),(F(0),F(1)),(F(1,25),F(2,47)),(F(0),F(1)))),(1,((F(3,8),F(46,100)),(F(0),F(1)),(F(1,25),F(2,47)),(F(0),F(1))))]
volume=[F(0),F(0)];c=[0,0];actual=[set(),set()]
for j,e in enumerate(ev,1):
    root,box=stack.pop()
    if 'split' in e:
        k=e['split'];a,b=box[k];h=(a+b)/2
        for interval in ((a,h),(h,b)):stack.append((root,box[:k]+(interval,)+box[k+1:]))
    else:
        actual[root].add(j);c[root]+=1;volume[root]+=prod(b-a for a,b in box)
assert not stack and actual[1]==events and actual[0]==set(sl) and c==[189,98886]
assert volume==[(F(3,8)-F(1,3))*(F(2,47)-F(1,25)),(F(46,100)-F(3,8))*(F(2,47)-F(1,25))]
out={'threshold':str(T),'nominal':str(F(49,2000)),'delta':str(F(1,2**40)),'leaf_counts':c,'root_volumes':list(map(str,volume)),'book_leaf_counts':totalbooks,'imports_and_source_object_hashes_verified':len(dependency),'import_names':sorted(dependency),'archive_sha256':sha(archive),'manifest_sha256':sha(freeze/'SCIENTIFIC_MANIFEST.json'),'endpoint_freeze_sha256':sha(w/'ENDPOINT_FREEZE.json')}
(w/'endpoint_replay.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
print('counts',c,'books',len(names),'verified module pairs',len(dependency))

