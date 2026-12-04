from pathlib import Path
import os,json,hashlib,subprocess,sys
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
h=Path(__file__).resolve().parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for s in ('cheap_stability.py','two_root_checks.py','cheap_verify.py'):
    subprocess.run([sys.executable,'-B',str(h/s)],timeout=30,check=True)
modules=['TwoRootCut','CheapMomentStability','CheapPhysicalMoment','CheapArithmetic']
files={n:sha(h/n) for n in ('CHEAP_CUT_STABILITY.md','cheap_stability.py','cheap_stability.json','cheap_verify.py','cheap_replay.json','two_root_checks.py','two_root_witnesses.json','global_bridge_checks.py','cheap_freeze.py')}
for n in modules:
    for ext in ('.lean','.olean','.log'):files[n+ext]=sha(h/(n+ext))
    text=(h/(n+'.log')).read_text(encoding='utf-8-sig')
    assert all(x not in text for x in ('sorryAx','error:','warning:')) and 'Classical.choice' in text
result=dict(assertion='For every finite simple triangle-free graph with a normalized nonnegative real weighting, if some actual cut costs at most 1/25 then beta<23999999/1000000000.',proof='CHEAP_CUT_STABILITY.md',external_published_input='none in cheap-cut branch',downstream='printed BCL 1.2(b,c) also gives the same strict threshold on the two density tails',controls=65,
            formal_scope='Finite signed four-cycle identity, parity and trace estimates, physical first-moment stabilization, numeric separation. Full end-to-end typed assembly from arbitrary cut to final bound remains open.',files=files)
(h/'cheap_freeze.json').write_text(json.dumps(result,indent=2))
print('receipt',sha(h/'cheap_freeze.json'))

