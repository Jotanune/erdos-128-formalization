import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import hashlib,json
P=Path(__file__).resolve().parent
def run():
    def get(n):return json.loads((P/n).read_bytes())
    def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
    d=get('frc6_candidates.json');pr=get('frc6_portfolio.json');bmin=get('frc6_binary_minima.json')
    bc=get('frc6_BCL_comparison.json')
    assert set(d)==set(pr)==set(bc['prices']) and len(d)==4
    assert {v['type'] for v in bc['catalog'].values()}=={1,23}
    for t,s in d.items():
        assert sha(P/s['snapshot'])==s['sha']
        assert all(F(v['price'])<0 for v in pr[t]['candidates'])
        for b in ('19/800','119/5000'):
            assert any(q['snapshot']==s['sha'] and q['b']==b and F(q['binary_min'])>0>F(q['fractional']) for q in bmin.values())
    rows=[v for x in pr.values() for v in x['candidates']]
    assert len(rows)==147 and len({r['label'] for r in rows})==139
    for lm,ns in [('FractionalSix',5),('FractionalSixLift',2)]:
        log=(P/(lm+'.log')).read_text(encoding='utf-8-sig')
        assert log.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==ns and 'sorry' not in log and 'error:' not in log
    targets=get('frc6_controls.json');controls=[i for a in targets.values() for i in a]
    assert len(targets)==6 and len(controls)==12 and sum(i['pairs'] for i in controls)==4608
    assert min(F(i['min_MC']) for i in controls)==0 and min(F(i['min_HC']) for i in controls)==F(455953,744980000)
    assert all(i['max_identity_residual']=='0' for i in controls)
    files=['frc6_contract.md','frc6_search.py','frc6_rows.py','frc6_prove.py','frc6_bcl.py','frc6_controls.py','frc6_freeze.py','frc6_candidates.json','frc6_portfolio.json','frc6_binary_minima.json','frc6_controls.json','frc6_BCL_comparison.json','frc6_BCL2103.14179.pdf','FractionalSix.lean','FractionalSix.log','FractionalSix.olean','FractionalSixLift.lean','FractionalSixLift.log','FractionalSixLift.olean','frc6_lean.sh','s4p_floor_sources.json','FRC6.md']+[q['snapshot'] for q in d.values()]
    registry=get('s4p_floor_sources.json')
    for s in registry['uniform']+registry['regions']:assert sha(P.parents[1]/s['path'])==s['sha']
    out=dict(roots=38,inputs=4,thresholds=['119/5000','19/800'],modes=10,policies=139,comparisons=147,
             independent_columns=410*147,minimum_exhaustions=len(bmin),matched_strict_against_all_binary=sum(F(z['binary_min'])>0 for z in bmin.values()),
             matched_strict_domains=8,graph_controls=6,weighted_trials=4608,minimum_MC='0',minimum_HC='455953/744980000',Lean='4.21.0',
             BCL={'type_leafed_cycle':23,'type_three_edges':1,'source':'https://arxiv.org/pdf/2103.14179#page=4'},
             external_inputs={m:sha(P.parents[1]/m) for m in ['global/gram.pkl.gz','c2_global/localcut.pkl.gz','audit/bridge_tables.json']},
             sha256={k:sha(P/k) for k in files},scope='separates fixed rationalized primal distributions; no complete density interval certified by this test')
    dst=P/'frc6_verified.json';dst.write_text(json.dumps(out,indent=2),encoding='utf-8');print(sha(dst))
if __name__=='__main__':run()
