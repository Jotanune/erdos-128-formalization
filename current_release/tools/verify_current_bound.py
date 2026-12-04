"""Authenticate the frozen 477/20000 instance and check its exact price tables.

This does not reconstruct the physical meaning of every row or replace Lean.
Only Python's standard library is needed. No solver or pickle is executed.
"""
import argparse
import hashlib
import json
import os
import re
from collections import Counter
from fractions import Fraction as F
from pathlib import Path, PurePosixPath

for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'
BASE = Path(__file__).resolve().parents[1]
ROOT = BASE / 'HYBRID_ERIKSSON_GLOBAL'
FREEZE = ROOT / 'ENTREGA_489/cases_477d20000'
EXPECTED = '64e639a0632a0acfce947a174ab59036b72ea7b5076bd8756cd3de5a27d8feb9'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def under(base, rel):
    q = PurePosixPath(rel)
    require(not q.is_absolute() and '..' not in q.parts and '\\' not in rel
            and ':' not in rel, 'unsafe path')
    return base.joinpath(*q.parts)

def run():
    require(sha(FREEZE / 'FREEZE.json') == EXPECTED, 'freeze digest')
    m = json.loads((FREEZE / 'FREEZE.json').read_bytes())
    require(m['b'] == '477/20000' and m['full_lean'] is False, 'theorem scope')
    for rel, digest in m['hashes'].items():
        require(sha(under(FREEZE / 'snapshot', rel)) == digest, 'frozen file: ' + rel)
    b = F(m['b'])
    at = 8*b
    tables = []
    terms = Counter()
    modules = []
    for n, band in enumerate(m['covered']):
        lo, hi, s, floor = [F(band[k]) for k in ('lo','hi','s','I')]
        require(0 < s <= b and 0 <= lo < hi <= F(1,2), 'interval premises')
        require(lo <= at < hi, 'density gap or unused interval')
        if n:
            require(lo == at, 'nonmatching closed endpoints')
        at = hi
        sides = {p['side'] for p in band['programs']}
        require(sides == ({'hi','lo'} if band['mask'] is not None else {'all'}), 'branch cover')
        if band['mask'] is not None:
            require(band['mask'] == 26 and F(band['pivot']) == F(2048,4823), 'branch scalar')
        for case in band['programs']:
            p = under(FREEZE/'snapshot', case['proof'])
            q = under(FREEZE/'snapshot', case['replay'])
            d, r = json.loads(p.read_bytes()), json.loads(q.read_bytes())
            require([F(d[k]) for k in ('lo','hi','b','minimum_cut_cost')] == [lo,hi,s,floor], 'program premises')
            require(r['dual_sha'] == sha(p) and r['differences'] == 0, 'counter linkage')
            require(d['columns'] == r['columns'], 'producer / counter disagreement')
            c = list(map(F, d['columns']))
            require(len(c) == 410 and max(c) == F(d['exact']) == F(case['maximum']) == F(r['certified_max']) < 0, 'strict exact prices')
            require(len(d['active_rows']) == case['terms'] == r['terms'], 'row count')
            conditional = []
            for label, weight in d['active_rows']:
                require(F(weight) > 0, 'nonpositive multiplier')
                require(not label[0].startswith('OB4_'), 'unlicensed objective row')
                terms[label[0].split('_')[0]] += 1
                if label[0].startswith(('B4S_', 'BR4_')):
                    conditional.append(label[0])
            if sides == {'all'}:
                require(not conditional, 'conditional row without a branch')
            else:
                allowed = {f"B4S_26_2048d4823_{case['side']}_{k}" for k in range(7)}
                require(set(conditional) <= allowed and len(conditional) == 1, 'branch direction')
            mod = case['module']
            src = under(FREEZE/'snapshot', 'ENTREGA_489/'+mod+'.lean').read_text(encoding='utf-8')
            require(not re.search(r'\b(sorry|admit|axiom)\b', src), 'proof placeholder')
            match = re.search(r'def columns : List Int := \[(.*?)\]', src, re.S)
            nums = [int(x) for x in match.group(1).split(',')]
            den = int(re.search(r'def denominator : Nat := (\d+)',src).group(1))
            worst = int(re.search(r'def worst : Int := (-?\d+)',src).group(1))
            require(den > 0 and [F(x,den) for x in nums] == c and max(nums) == worst < 0, 'Lean data instance')
            require('#print axioms '+mod+'.strict_on_every_type' in src, 'missing axiom query')
            modules.append(mod)
            tables.append({'interval':n, 'side':case['side'], 'maximum':str(max(c)), 'terms':len(d['active_rows']), 'module':mod})
    require(at == F(1,2) and m['gaps'] == [], 'upper endpoint')
    require(len(m['covered']) == m['intervals'] == 32 and len(tables) == m['programs'] == 33, 'cover counts')
    require(len(tables)*410 == m['prices'] == 13530 and modules == m['lean_modules'], 'instance population')
    receipt = json.loads((ROOT/'ENTREGA_489/cases_477d20000_receipt.json').read_bytes())
    require(receipt['hash'] == EXPECTED and receipt['compiled'] == modules and receipt['full_lean'] is False, 'archived compilation receipt')
    return {'result':'PASS', 'scope':'frozen integrity, rational table signs, closed density cover, branch directions and Lean data correspondence; NOT a complete physical-row or Lean proof replay',
            'bound':str(b), 'freeze_sha256':EXPECTED, 'authenticated_frozen_files':len(m['hashes']),
            'intervals':32, 'programs':33, 'prices':13530, 'full_lean':False,
            'active_row_occurrences':sum(terms.values()), 'row_prefix_counts':dict(sorted(terms.items())), 'tables':tables}

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    report = run()
    if args.report:
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('tables','row_prefix_counts')},indent=2))
