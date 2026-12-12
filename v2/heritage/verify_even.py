"""Audit the recorded transitive closure of the even-root Gram theorem.

Usage after replaying Even.Result from source with the distribution build.
    python -B verify_even.py --formal path/to/formal > gram.json
A receipt audit is complementary to a clean Lean compilation.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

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
    data = {x: sha(src/x) for x in re.findall(r'(?<!\w)\w+Data%\s+"(data/[\w/.-]+)"', raw)}
    key = hashlib.sha256(json.dumps([version, sha(lean), deps, data], sort_keys=True).encode()).hexdigest()
    assert note['key'] == key and note['module'] == name and note['version'] == version, name
    assert note['dependencies'] == deps and note['inputs'] == data and note['source'] == sha(lean)
    assert note['object'] == sha(root/'obj'/rel.with_suffix('.olean')), name
    assert note['threads'] == 1 and note['ok'] and note['exit'] == 0
    assert 'sorryAx' not in note['output'] and 'declaration uses' not in note['output']
    reported = re.findall(r"'[\w.₀-₉']+' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",
                          note['output'])
    ax = {a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', note['output'])
          for a in group.split(',') if a.strip()}
    assert ax == set(note['axioms']) and ax <= names
    calls = len(re.findall(r'\bnative_decide\b', raw))
    if name.startswith('Even.'):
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


main = visit('Even.Result')
assert set(own) == {'Even.'+p.stem for p in (src/'Even').glob('*.lean')}
assert set(own['Even.Result']['axioms']) == names
assert lit['Even.Result'][0].startswith("'L128.Bound23.Lanes.gram_prices' depends on axioms:")
for k in ('Even.Transfer', 'Even.Totals', 'Even.Assemble', 'Even.Sample'):
    assert 'Lean.ofReduceBool' not in own[k]['axioms'] and lit[k]
meta = src/'data/even/index.json'
d = json.loads(meta.read_bytes())
assert len(d['nodes']) == 14 and len(d['blocks']) == 48
assert d['hosts'] == 410 and d['cells'] == 14*48*410
assert d['denominator'] == 40320*10**20 and d['ranks'] == 23660
assert d['targets_sha256'] == data_files['data/even/targets.bin']
assert 'data/even/perms.bin' in data_files
for i,b in enumerate(d['blocks']):
    assert i == b['number'] and b['roots'] in (0, 2, 4, 6)
    assert data_files[f'data/even/k{i}.bin'] == b['kernel_sha256']
    assert data_files[f'data/even/f{i}.bin'] == b['factors_sha256']
assert len(data_files) == 98
n = len(d['nodes'])*sum(b['dim']**2 for b in d['blocks'])
assert n == 1372952
report = dict(scope='Nonnegative aggregate of group 3 on each active slab, six programs',
              version=version, source_closure=main, project_modules=len(saved), own_modules=len(own),
              source_keys=saved, modules=own, direct_compiled_checks=native,
              imported_modules_with_native_decide=sorted(inherited), printed=lit, data=data_files,
              metadata=sha(meta), hosts=d['hosts'], permutations=40320,
              ordered_samples=d['hosts']*40320, root_sizes=[0, 2, 4, 6],
              nodes=d['nodes'], kernel_entries=n, blocks=len(d['blocks']), squares=d['ranks'],
              cells_reconciled_in_python=d['cells'])
print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
