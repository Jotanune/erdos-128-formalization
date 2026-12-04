import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from slab477_residue import *
import random
def check(g,w):
    n=len(w);s=sum(w);end=1<<n;edges=[(i,j,w[i]*w[j]) for i,j in itertools.combinations(range(n),2) if g[i][j]]
    en=[0]*end
    for t in range(1,end):
        unit=t&-t;i=unit.bit_length()-1;past=t^unit
        en[t]=en[past]+w[i]*sum(w[j]*g[i][j] for j in range(n) if (past>>j)&1)
    whole=end-1;I=min(en[t]+en[whole^t] for t in range(end));rng=random.Random(91633);trials=[]
    for r in range(64):
        A=B=0;ind=list(range(n));rng.shuffle(ind)
        for j in ind:
            jbit=1<<j
            if rng.randrange(3)==0 and en[A|jbit]==0:A|=jbit
            elif rng.randrange(2)==0 and en[B|jbit]==0:B|=jbit
        rest=whole^A^B;R=sum(w[i] for i in range(n) if rest>>i&1)
        assert en[A]==0 and en[B]==0
        eab=en[A|B];minimum=None;q=rest
        while True:
            k=en[q]+en[rest^q];minimum=k if minimum is None else min(k,minimum)
            if q==0:break
            q=(q-1)&rest
        exact=en[whole]-eab-en[rest]+2*minimum-2*I;assert exact>=0
        for mode,(a,d) in CURVES.items():
            cap=a*R*R+2*d*en[rest];assert cap>=minimum
            trials.append((en[whole]-eab-en[rest]+2*cap-2*I)/s**2)
    return dict(policies=64,curve_scores=len(trials),minimum=str(min(trials)))
def main():
    sys.path.insert(0,str(H/'structural'));from verify_structural import named
    d={k:[check(g,w) for w in ([1]*len(g),[1+(7*i+1)%5 for i in range(len(g))])] for k,g in named().items()}
    assert len(d)==6;emit('slab477_residue_controls.json',d)
if __name__=='__main__':main()

