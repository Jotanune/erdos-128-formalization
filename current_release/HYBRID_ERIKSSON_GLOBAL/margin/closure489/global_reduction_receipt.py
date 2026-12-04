from pathlib import Path
import os,json,hashlib
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ[k]='1'
h=Path(__file__).resolve().parent
r=h.parents[2]
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
F={}
for n in ('GlobalDensityBridge','PrintedBCL','PrintedPortfolio'):
 for ext in ('.lean','.olean','.log'):F[n+ext]=H(h/(n+ext))
 s=(h/(n+'.log')).read_text(encoding='utf-8-sig')
 assert not any(c in s for c in ('error:','sorryAx','warning:')) and 'Classical.choice' in s
for k in ('physical_checks.json','global_bridge_checks.py','global_reduction_receipt.py'):F[k]=H(h/k)
dependencies={p:H(r/'arxiv_suite_v2/lean_suite'/p) for p in (n+'.lean' for n in ('Main_SmallCutPhysical','Main_SmallCutMoment','Main_SmallCutScalar','Main_DensityClones','Main_ForestDensity','Main_DensityEndpoint','Main_DensityBoundary','Main_DiscreteCompletion','Main_PureCut'))}
s=dict(modules=F,suite_dependencies=dependencies,input='BCL Max Cuts in Triangle-free Graphs Thm 1.2(b,c), density e/binom(n,2), sufficiently large n',output='beta>3/125 implies .2486<2E(w)<.3197 and all cut costs >1/25; both density endpoints included in the tail proof',endpoint_scope='the endpoint beta<=3/125 follows once strict violators in the central band are excluded',source='https://arxiv.org/html/2103.14179v1#S1.Thmtheorem2',weighted_controls=20)
(h/'global_reduction_receipt.json').write_text(json.dumps(s,indent=2))
print(H(h/'global_reduction_receipt.json'))

