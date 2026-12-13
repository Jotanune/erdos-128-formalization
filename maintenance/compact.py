"""Read the pinned public tree. Optionally materialize two regenerated source families outside it."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

BASE = 'd26e5a482204e59e8509d5843cd43778425c6415'
ROOT = Path(__file__).resolve().parents[1]
GIT = ['git', '-c', 'safe.directory=' + ROOT.as_posix(), '-C', str(ROOT)]
PREFIX = 'v2/formal/src/'


def sources():
    rows = subprocess.check_output(GIT + ['ls-tree', '-r', BASE]).splitlines()
    with subprocess.Popen(GIT + ['cat-file', '--batch'], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for line in rows:
            if not line.endswith(b'.lean'):
                continue
            fields, name = line.split(b'\t', 1)
            oid = fields.split()[2]
            proc.stdin.write(oid + b'\n')
            proc.stdin.flush()
            obj, kind, size = proc.stdout.readline().split()
            raw = proc.stdout.read(int(size))
            if obj != oid or kind != b'blob' or len(raw) != int(size) or proc.stdout.read(1) != b'\n':
                raise ValueError('Git blob framing error')
            yield name.decode(), raw
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('git cat-file failed')


def instances():
    # The input indices determine all proof names, data references and bounds.
    for i in range(107):
        key = f'H{i:03d}'
        yield 'Balance/Cuts/Totals/' + key + '.lean', f"""import Balance.Cuts.Permute
namespace L128.Balance.Cuts
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
theorem {key} : Covered {i} {i+1} := certify (by decide +kernel)
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.{key}
"""
    for i in range(97):
        k = f'{i:03d}'
        yield 'Operator/Data/C' + k + '.lean', f"""import Operator.Apply

namespace L128.Bound23.Operator.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
universe u

def pack{k} : List Decomp := operatorData% "data/operator/D{k}.bin"
def values{k} : List Quote := operatorQuote% "data/operator/Q{k}.bin"
theorem psd{k} : pack{k}.all Decomp.test = true := by native_decide
theorem base{k} : pack{k}.all (fun d => d.stencil.test) = true := by decide +kernel
theorem projection{k} : confirms Price.Atlas.page pack{k} values{k} = true := by native_decide
theorem paid{k} : Approved.{{u}} values{k} :=
  obtain_all Price.Atlas.complete psd{k} base{k} projection{k}
#print axioms paid{k}
end L128.Bound23.Operator.Data
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, help='new directory outside the checkout')
    out = parser.parse_args().out
    if out and (out.resolve().is_relative_to(ROOT) or out.exists()):
        parser.error('choose a new path outside the checkout')
    graph = json.loads(subprocess.check_output(GIT + ['show', BASE + ':v2/reference/closure.json']))
    closure = set()
    todo = ['Bound23.Final']
    while todo:
        key = todo.pop()
        if key in closure or key not in graph:
            continue
        closure.add(key)
        todo.extend(graph[key]['dependencies'])
    principals = json.loads(subprocess.check_output(GIT + ['show', BASE + ':v2/reference/principal.json']))
    proof = set(principals['L128.Bound23.original']['local_modules'])
    if not proof <= closure:
        raise ValueError('proof outside import closure')
    printed = {PREFIX + f: s.encode() for f, s in instances()}
    rows = {}
    frequency = Counter()
    prototypes = Counter()
    for path, data in sources():
        digest = hashlib.sha256(data).hexdigest()
        module = path[len(PREFIX):-5].replace('/', '.') if path.startswith(PREFIX) else ''
        if module and graph[module]['source'] != digest:
            raise ValueError('module pin mismatch ' + module)
        if path in printed and printed[path] != data:
            raise ValueError('generator mismatch ' + path)
        # An operational screen. A common skeleton is not evidence of mathematical equivalence.
        skeleton = re.sub(rb'0x[0-9a-fA-F]+|[0-9]+', b'#', data)
        pattern = (path.rpartition('/')[0], hashlib.sha256(skeleton).digest())
        frequency[pattern] += 1
        literals = sum(len(m[0]) for m in re.finditer(rb'0x[0-9a-fA-F]{256,}|[0-9]{256,}', data))
        rows[path] = (module, digest, pattern, len(data.splitlines()), len(data), literals)
        if path in printed:
            prototypes[path[len(PREFIX):].split('/')[0]] += 1
    if set(printed) - rows.keys() or set(graph) != {x[0] for x in rows.values() if x[0]}:
        raise ValueError('incomplete source coverage')
    if any((p.startswith(PREFIX+'Balance/Cuts/Totals/H') or p.startswith(PREFIX+'Operator/Data/C'))
           and p not in printed for p in rows):
        raise ValueError('unexpected family member')
    groups = {}
    seen = set()
    for p in sorted(rows, key=lambda x: (not x.startswith('v2/'), x)):
        mod, digest, pattern, lines, size, literals = rows[p]
        project = 'v2' if p.startswith('v2/') else 'legacy'
        scope = 'root imports' if mod in closure else 'other'
        screen = 'template' if frequency[pattern] >= 3 else 'residual'
        labels = ['total', project, project+' '+screen]
        if project == 'v2':
            labels.extend([scope, scope+' '+screen])
        if mod in proof:
            labels.extend(['proof', 'proof '+screen])
        if mod.startswith('Bound23.Terms.'):
            labels.append('term tables')
        if digest in seen:
            labels.append(project+' exact extra copies')
        seen.add(digest)
        if p in printed:
            labels.append('regenerated')
        for label in labels:
            groups.setdefault(label, Counter()).update(files=1, lines=lines, bytes=size, literal_bytes=literals)
    if out:
        out.mkdir(parents=True, exist_ok=False)
        for p, data in printed.items():
            dest = out / p
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            if dest.read_bytes() != data:
                raise IOError(p)
    timings = {}
    for family in ('Balance.Cuts.Totals.H', 'Operator.Data.C', 'Bound23.Terms.'):
        seconds = [v['seconds'] for m, v in graph.items() if m.startswith(family)]
        timings[family] = dict(sum=round(sum(seconds), 5), max=max(seconds))
    print(json.dumps(dict(commit=BASE, families=prototypes, groups=groups, archived_seconds=timings), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
