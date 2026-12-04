from audit_fraction import *
from search_quota import makevar,B0,L,U
import numpy as np
import cubic
from audit_cubic import cellproof
def direct(G,ref,cs,d,co):
    t=len(ref);assert t==5 and len(cs)==len(masklist(ref))
    sm=dict(zip(masklist(ref),cs));rt=rootmaps(ref);tot=[0]*10
    for R0 in itertools.combinations(range(8),t):
        prs=rt.get(key(G,R0),())
        if not prs:continue
        B=tuple(x for x in range(8) if x not in R0)
        for perm in prs:
            R=tuple(R0[i] for i in perm);sign={x:sm[sum(G[x][v]<<i for i,v in enumerate(R))] for x in B}
            for i,j,k in itertools.permutations(B):
                ed=G[i][j];x,y,z=sign[i],sign[j],sign[k]
                sums=(4*d**3,2*d**3*ed,ed*d*(d*d+x*y),4*d*x*y,2*d*d*ed*x,2*d*d*ed*z,2*d*ed*x*z,0,4*d*d*x,4*x*y*z)
                tot=[a+b for a,b in zip(tot,sums)]
    return sum(a*b for a,b in zip(tot,co))/(4*math.factorial(8)*d**3)
def exhaustive(p,h,n,co):
    # The binary price is a Boolean polynomial of degree three. Its complete value table
    # is the integer Walsh-Hadamard transform of coefficients grouped by symmetric difference.
    den=math.lcm(*(x.denominator for x in p));pw=np.array([int(x*den) for x in p],dtype=object)
    cden=math.lcm(*(x.denominator for x in co));c=[int(x*cden) for x in co]
    import library
    Z=np.tensordot(library.tables()[5,h].astype(object),pw,axes=([1],[0]))
    K,E,S=Z;T=cubic.cubetables()[h];tri=T[0];cube=pw@T[1].astype(object)
    arr=np.zeros(1<<n,dtype=object);arr[0]=4*c[0]*K.sum()+(2*c[1]+c[2])*E.sum()
    for i in range(n):
        arr[1<<i]+=2*c[4]*E[i].sum()+2*c[5]*S[:,i].sum()+4*c[8]*K[i].sum()
        for j in range(n):arr[(1<<i)^(1<<j)]+=c[2]*E[i,j]+4*c[3]*K[i,j]+2*c[6]*S[i,j]
    for (i,j,k),v in zip(tri.T,cube):arr[(1<<int(i))^(1<<int(j))^(1<<int(k))]+=4*c[9]*v
    for j in range(n):
        half=1<<j;rows=arr.reshape(-1,half*2);x=rows[:,:half].copy();y=rows[:,half*1:].copy()
        rows[:,:half]=x+y;rows[:,half:]=x-y
    i=int(arr.argmin());price=F(int(arr[i]),4*math.factorial(8)*cden*den)
    return price,[(-1 if i>>j&1 else 1) for j in range(n)]
def main():
    start=time.monotonic();z=json.loads((D/"fractional_cubic_matching.json").read_bytes());r=z["examples"][0];h=r["h"]
    primal=H/"c2_global"/"ratchet"/z["primal"];assert hashlib.sha256(primal.read_bytes()).hexdigest()==z["sha256"]
    p=[max(F(0),F.from_float(float(t))) for t in np.load(primal)["primal"]];s=sum(p);p=[x/s for x in p]
    co=cubic.coefs(B0,F(r["ell"]),r["a"],r["k"],F(r["j"]),L,U)
    A0,slope,iu,sqm,dc,sp,sd,unused,ss,cb=co;assert iu==1 and dc==r["a"] and sd==r["k"] and unused==0
    proofs=[cellproof([A0+2*B0+slope*y,g*(ss+(sp+dc)*y)-(y-4*B0),sqm+2*B0+sd*y,g*cb]) for y in (L,U) for g in (-1,1)]
    gs=gen_tf_graphs_up_to(8);ref=gs[5][1][h];mats=[direct(G,ref,r["sign"],100,co) for G in gs[8][1]]
    from search_quota import row
    arr,d=row(5,h,co,r["sign"],100);assert all(x==F(int(v),d) for x,v in zip(mats,arr))
    frac=sum(x*y for x,y in zip(mats,p));assert frac==F(r["price"])
    opt,vs=exhaustive(p,h,len(r["sign"]),co);bcols=[direct(G,ref,vs,1,co) for G in gs[8][1]]
    assert opt==sum(x*y for x,y in zip(bcols,p)) and frac<opt
    res=dict(fractional_min_found=str(frac),binary_optimum=str(opt),difference=str(frac-opt),binary_boxes=1<<len(vs),binary_minimizer=vs,fractional_policy=r,four_endpoint_Bernstein=proofs,independent_coefficients=820,comparison_residual=0,primal_sha256=z["sha256"],seconds=time.monotonic()-start)
    (D/"fractional_cubic_exact.json").write_text(json.dumps(res,indent=2),encoding="utf-8")
    print(frac,opt,float(opt),res["seconds"])
if __name__=="__main__":main()

