from fractional import *
from hashlib import sha256
from time import monotonic
def main(tag):
    root=C/"ratchet"/(tag+"_primal.npz");d=read(ME/("quota_"+tag+".json"));q=min(d["rows"],key=lambda x:F(x["score"]));v=q["v"];b,l,h=map(F,(d["b"],d["l"],d["u"]))
    P=np.load(root)["primal"];f=[max(F(0),F.from_float(float(w))) for w in P];nf=math.lcm(*(x.denominator for x in f));pp=np.array([int(x*nf) for x in f],dtype=object)
    s=q["t"];M=arm.tables()[s,q["h"]];co=bal.coeff_bal(b,F(q["ell"]),q["a"],q["k"],l/2,h/2) if s==5 else arm.coeff(s,b,F(q["ell"]),q["a"],q["k"],h/2)
    num,den=vector(M,co,v,q["den"]);s1=F(int(pp@num),int(pp.sum())*den);assert s1==F(q["score"])
    K,E,S,*V=[np.tensordot(pp,m.astype(object),axes=(0,0)) for m in M];dco=math.lcm(*(t.denominator for t in co));a=[int(x*dco) for x in co]
    const=4*a[0]*K.sum()+(2*a[1]+a[2])*E.sum();lin=2*a[4]*E.sum(axis=1)+2*a[5]*S.sum(axis=0)
    J=a[2]*E+4*a[3]*K+2*a[6]*S+(2*a[7]*V[0] if V else 0)
    n=len(lin);k=n//2
    assert n<=24
    def signs(k):
        return ((np.arange(2**k)[:,None]>>np.arange(k))%2*2-1).astype(object)
    left,right=signs(k),signs(n-k)
    left_cost=left@lin[:k]+np.sum((left@J[:k,:k])*left,axis=1)
    right_cost=right@lin[k:]+np.sum((right@J[k:,k:])*right,axis=1)
    cross=left@(J[:k,k:]+J[k:,:k].T)
    best=None;state=None
    for j in range(len(left)):
        vals=const+left_cost[j]+right_cost+right@cross[j];i=int(np.argmin(vals));s0=int(vals[i])
        if best is None or s0<best:best=s0;state=list(map(int,[*left[j],*right[i]]))
    binary=F(best,4*dco*arm.DEN*int(pp.sum()));dd,dden=vector(M,co,state,1)
    assert binary==F(int(pp@dd),int(pp.sum())*dden)
    store("quota_binary_"+tag+".json",dict(primal=tag,sha256=sha256(root.read_bytes()).hexdigest(),normalized_rational_weights=list(map(int,pp)),den=int(pp.sum()),
        signature_fractional=q,signature_binary=state,all_binary=2**n,binary_minimum=binary,best_fractional=s1,difference=s1-binary))
    print(tag,2**n,binary,s1,s1-binary)
if __name__=="__main__":main(sys.argv[1])

