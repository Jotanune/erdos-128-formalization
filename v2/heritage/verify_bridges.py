"""Audit the recorded transitive closure of a selected group of finite proofs.

Usage after replaying the named proof roots from source with the distribution build.
    python -B verify_bridges.py --formal path/to/formal PetersenCurve.Optimal > checked.json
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
args.add_argument('modules', nargs='+')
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
    reported = re.findall(r"'[^\r\n]*?' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",
                          note['output'])
    ax = {a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', note['output'])
          for a in group.split(',') if a.strip()}
    assert ax == set(note['axioms']) and ax <= names
    calls = len(re.findall(r'\bnative_decide\b', raw))
    if name.split('.')[0] in groups:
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



groups={m.split('.')[0] for m in opt.modules}
assert all(re.fullmatch(r'(?:PetersenCurve|PetersenStability|Helpers|Projection|Fork|Accord|Curve|Colours|Bound23|Density|Tariff)(?:\.[A-Za-z0-9_]+)+',m)for m in opt.modules)
roots={m:visit(m)for m in sorted(set(opt.modules))}
print(json.dumps({'version':version,'roots':roots,'modules':len(saved),
    'sources':{m:p['source']for m,p in own.items()},'axiom_reports':lit,
    'compiled_checks':native,'other_modules_containing_native_decide':sorted(inherited),
    'numerical_data':data_files,'dependencies':saved},sort_keys=True,ensure_ascii=False,indent=2))

