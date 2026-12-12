"""Audit the recorded transitive closure of the quota and restriction theorems.

Usage after replaying Chambers.Result, Chambers.Profiles and Chambers.Native from source with the distribution build.
    python -B verify_chambers.py --formal path/to/formal > checked.json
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
root = args.parse_args().formal.resolve()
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
    if name.startswith('Chambers.'):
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


def receipt_inputs():
    root = src/'data/chambers'
    read = lambda k: json.loads((root/(k+'.json')).read_bytes())
    meta, costs, cuts = map(read, ['index','scales','restriction'])
    rs = meta['records']
    assert [v['group'] for v in rs] == ['five']*66+['B']*154+['C']*6
    assert len({v['ticket'] for v in rs}) == 226
    assert len(meta['members']) == 102
    assert set(v['index'] for v in meta['members']) == set(range(66))
    for member in meta['members']:
        assert member['sha256'] == rs[member['index']]['sha256']
    freq = Counter()
    coordinate = Counter()
    matrices = Counter()
    repeated = 0
    for i,rec in enumerate(rs):
        assert rec['id'] == i
        g = rec['group']
        for k,r in [('ticket','t'),('evidence','c')]:
            assert data_files['data/chambers/'+r+str(i)+'.bin'] == rec[k]
        blob = (root/f't{i}.bin').read_bytes()
        assert len(blob)%24 == 0
        v = [int.from_bytes(blob[k:k+24], 'little') for k in range(0,len(blob),24)]
        west, n, edges, den, classes, terms, a, b = v[:8]
        assert west == int(g=='B') and n == 4+(g=='five') and den > 0
        assert classes == rec['features'] and terms == rec['terms']
        assert len(v) == 72+4*(classes+terms) and max(v[8:72]) < classes
        assert a+b > 0
        if g=='C': assert a == b == 1
        e = lambda i,j: (edges>>(8*i+j)) & 1
        assert all(not e(j,j) and all(e(j,k)==e(k,j) for k in range(n)) for j in range(n))
        assert not any(e(j,k)*e(k,l)*e(l,j) for j in range(n)for k in range(n)for l in range(n))
        raw = (root/f'c{i}.bin').read_bytes()
        length = int.from_bytes(raw[:8],'little')
        blocks = struct.unpack_from('<'+'Q'*length,raw,8)
        m = 0
        squares = 0
        for zone,number in enumerate((20,26 if west else 28,16)):
            assert blocks[m] == number
            m += 1
            for _ in range(number):
                kind,size,rank = blocks[m:m+3]
                assert kind < 30 and 4 <= size <= 40 and 0 <= rank <= size
                matrices[g] += 1
                squares += rank
                m += 3+size*rank
        assert m == length and len(raw)==8+8*m+96*rec['witness'] and squares == rec['squares']
        freq[g] += squares
    assert sum(freq.values()) == 86281
    assert len(data_files)==452
    repeated=sum(rs[v['index']]['squares']for v in meta['members'])
    assert len(costs)==160
    for j,c in enumerate(costs):
        g=c['program']
        assert c['index']==66+j and rs[66+j]['group']==g
        assert c['divisor']>0 and c['ident']==(2842+j if g=='B' else 29+j-154)
        assert c['cells']==410*(3 if g=='B' else 2)
        coordinate[g]+=c['cells']
    assert sum(coordinate.values()) == 194340
    assert [q['new']for q in cuts] == list(range(21))+[22,23]
    for q in cuts:
        assert q['divisor'] in (13169,26338)
        assert q['index']==(q['old'] if q['old']<1002 else q['old']-1199+1002)
    return dict(certificates_sha256=meta['original'],tickets=len(rs),five_root_occurrences=102,
                five_root_distinct=66,squares_distinct_by_family=freq,matrices_by_family=matrices,
                five_root_squares_with_multiplicity=repeated,quota_cells=coordinate,
                restricted_cells=820*len(cuts),restrictions=cuts,
                metadata={k+'.json':sha(root/(k+'.json'))for k in ('index','scales','restriction')})

roots = {k:visit('Chambers.'+k) for k in ('Profiles','Result','Native')}
assert set(own)=={'Chambers.'+p.stem for p in (src/'Chambers').glob('*.lean')}
for k in ('Claims','Checks','Receipts','Envelope','Frames','Products','Rapid','Restriction'):
    assert 'Lean.ofReduceBool' not in own['Chambers.'+k]['axioms'] and lit['Chambers.'+k]
for k,n in [('Profiles','Chambers.fifth_valid'),('Native','Restrict.prices'),('Result','Chambers.prices')]:
    hits = [s for s in lit['Chambers.'+k]if s.startswith("'L128.Bound23.Price."+n+"' ")]
    assert len(hits)==1 and 'Lean.ofReduceBool' in hits[0]
report = dict(scope='All quota rows, five-root conditional prices and 23 central restrictions',
              version=version, source_closure=roots, project_modules=len(saved), own_modules=len(own),
              source_keys=saved, modules=own, direct_compiled_checks=native,
              imported_modules_with_native_decide=sorted(inherited), printed=lit, data=data_files,
              measurements=receipt_inputs())
print(json.dumps(report,indent=2,sort_keys=True,ensure_ascii=False))
