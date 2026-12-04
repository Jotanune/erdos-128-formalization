"""Independent Bernstein positivity verifier and tail moment recount for strongest three cubic cuts."""
from audit_rows import *
import cubic
def cellproof(cs):
    def f(t):return sum(x*t**i for i,x in enumerate(cs))
    def der(t):return sum(i*x*t**(i-1) for i,x in enumerate(cs) if i)
    stack=[(Q(0),Q(1),0)];n=0;deep=0
    while stack:
        l,h,d=stack.pop()
        assert d<48,"unresolved positivity"
        w=h-l
        z=[f(l),f(l)+w*der(l)/3,f(h)-w*der(h)/3,f(h)]
        if min(z)>=0:n+=1;deep=max(deep,d);continue
        assert f((l+h)/2)>=0
        stack.extend([(l,(l+h)/2,d+1),((l+h)/2,h,d+1)])
    return n,deep
def audit(tag,b):
    start=time.monotonic();L,H=Q(1243,10000),Q(3197,20000)
    pfile=D/(tag+"_primal.npz");f=D/(tag+"_cubic.json");proposal=json.loads(f.read_bytes())[:3]
    import numpy as np
    vec=list(map(Q.from_float,map(float,np.load(pfile)["primal"])));mass=sum(vec)
    G=gen_tf_graphs_up_to(8);output=[]
    for r in proposal:
        n=r["label"];_,h,e,a,k,j,signs=n.split("_");h,a,k=int(h),int(a),int(k)
        assert abs(a)<=1 and abs(a)+abs(1+k)<=2
        co=cubic.coefs(b,Q(e),a,k,Q(j),L,H)
        A0,slope,I,sqm,dc,sp,sd,unused,ss,cb=co
        assert I==1 and dc==a and sd==k and unused==0
        cells=[]
        for rho in (L,H):
            for g in (-1,1):
                # Signed difference row - physical price, |s|=t and s=g*t.
                poly=[A0+2*b+slope*rho,g*(ss+(sp+a)*rho)-(rho-4*b),sqm+2*b+k*rho,g*cb]
                cells.append(cellproof(poly))
        A=G[5][1][h];masks=[m for m in range(32) if all(not(A[i][j] and m>>i&1 and m>>j&1) for i,j in itertools.combinations(range(5),2))]
        sm={m:(1 if c=="+" else -1) for m,c in zip(masks,signs)};assert len(signs)==len(masks)
        lut=lookup(G,5,[h]);expected=[]
        for K in G[8][1]:
            arr=[0]*10
            for S in itertools.combinations(range(8),5):
                ent=lut.get(signature(K,S),[])
                if not ent:continue
                B=tuple(i for i in range(8) if i not in S)
                ed=tuple((i,j) for i,j in itertools.combinations(range(3),2) if K[B[i]][B[j]])
                for hh,perm in ent:
                    roots=[S[i] for i in perm];vs=[sm[sum(K[b0][i]<<j for j,i in enumerate(roots))] for b0 in B]
                    raw=tail(vs,ed)+[8*sum(vs),24*math.prod(vs)]
                    for j,x in enumerate(raw):arr[j]+=x
            expected.append(sum(x*y for x,y in zip(arr,co))/(4*math.factorial(8)))
        _,num,den=cubic.regenerate_cub(n,b,L,H)
        assert expected==[Q(int(i),den) for i in num]
        margin=sum(z*x for z,x in zip(expected,vec))/mass
        assert str(margin)==r["margin"] and margin<0
        output.append(dict(label=n,margin=str(margin),four_endpoint_Bernstein_leaf_counts=[a[0] for a in cells],max_depth=max(a[1] for a in cells),residual=0))
    data=dict(threshold=str(b),certified_examples=len(output),host_coefficients=410*len(output),primal_sha256=hashlib.sha256(pfile.read_bytes()).hexdigest(),checks=output,seconds=time.monotonic()-start)
    (D/(tag+"_cubic_verification.json")).write_text(json.dumps(data,indent=2),encoding="utf-8")
    print(data["host_coefficients"],output[0],data["seconds"])
if __name__=="__main__":audit(sys.argv[1],Q(sys.argv[2]))

