"""Instantiate the previously proved universal cut-floor theorem at new rational thresholds."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as Q
import ast,math,json,sys
D=Path(__file__).resolve().parent
src=(D.parent/"margin/closure489/generate_floor_instances.py").read_text("utf8")
funcs=[s for s in ast.parse(src).body if isinstance(s,ast.FunctionDef) and s.name in ("lit","make")]
ns=dict(Q=Q,w=D);exec(compile(ast.Module(body=funcs,type_ignores=[]),"floor_template","exec"),ns)
def get(b):
    B=Q(b);C=Q(1,25)-Q(5,2)*(Q(3,125)-B)
    # Strictly pay the nonzero discriminant of the quadratic lower majorant.
    C-=Q(math.ceil((Q(1,25)-C)**2*Q(200000000)),100000000)
    tag="Price"+str(B.numerator)+"D"+str(B.denominator)
    for k in range(960,1040):
        m=Q(k,10000);mid=min(Q(375,1000),Q(math.floor((1-math.sqrt(float(C/m)))*100000),100000))
        if mid<=Q(1,3):continue
        for c in (mid,mid-Q(1,100000),mid-Q(1,1000)):
            try:return ns["make"](tag,B,C,m,c)
            except AssertionError:continue
    print("formula failed",b,flush=True)
def main():
    out=[]
    for b in sys.argv[1:]:
        r=get(b)
        if r:out.append(r);print(r,flush=True)
    (D/"intermediate_floors.json").write_text(json.dumps(out,indent=2),"utf8")
if __name__=="__main__":main()
