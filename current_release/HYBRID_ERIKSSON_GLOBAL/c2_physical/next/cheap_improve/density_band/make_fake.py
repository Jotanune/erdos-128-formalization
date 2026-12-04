import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
from pathlib import Path
here=Path(__file__).parent
txt=(here.parent/"central_cutall_witness.py").read_text()
txt=txt[:txt.index('if __name__=="__main__"')]
txt=txt.replace("def candidate(T,f,hi=Q(3197,10000),i=Q(1,25)):","def candidate(T,f,hi,i,x):").replace("I=i;x=Q(2,5);y=1-x","I=i;y=1-x")
txt=txt.replace("    if sig<0:return",'''    if sig<0 or mu<4*T or j<0 or not 0<=i-j<=x*x/4 or j>y*y/4:return
    C=hi/2-i
    if T>(i-j)+q*C+q*q*j:return
    if C>x*y or C<max(2*(i-j),2*j):return''')
txt+=r'''
if __name__=="__main__":
    import sys
    T,i,rho=map(Q,sys.argv[1:4])
    best=None
    for xi in range(377,431):
        x=Q(xi,1000)
        for fj in range(1,60):
            w=candidate(T,Q(fj,60),rho,i,x)
            if w and (best is None or w["gap"]>best["gap"]):best=w
    if best:
        assert best["density"]==rho and best["I"]==i
        fn="witness_"+"_".join(str(z).replace("/","d") for z in [T,i,rho])+".json"
        (out/fn).write_text(json.dumps({k:str(v) for k,v in best.items()},indent=2))
        print(fn,"cap excess",float(best["gap"]))
    else:print("no witness in this discretization")
'''
(here/"obstruction.py").write_text(txt)


