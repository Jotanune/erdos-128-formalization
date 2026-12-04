from exchange import *
from scipy.optimize import minimize_scalar
I=F(2,47)
def jbox(box):
    (xl,xh),(zl,zh),_,_=box
    assert xl>=F(3,8) and xh< F(1,2)
    yl=1-xh;yh=1-xl;j0=4*B*yl**2;j1=4*B*yh**2
    psi=lambda x:x*(F(1,2)-x)/2
    klo=min(I,I+psi(xh)-B);khi=min(I,I+psi(xl)-B)
    return yl,yh,min((1-z)*j0+z*klo for z in (zl,zh)),max((1-z)*j1+z*khi for z in (zl,zh))
def quadratic(A,B,C,lo,hi):
    point=min(hi,max(lo,B/(2*A)))
    return C+B*point-A*point**2
def bound(data,tau):
    yl,yh,jl,jh=data
    kl=yl-1/2 if type(yl) is float else yl-F(1,2)
    kh=yh-1/2 if type(yl) is float else yh-F(1,2)
    db=float(B) if type(yl) is float else B
    c=float(M/2) if type(yl) is float else M/2
    z1=quadratic(1+4*db,8*db*yh-tau,jh-4*db*yl**2,0,kh)
    z2=quadratic(1,(jh-db)/kl-tau,0,kl,c)
    mu=(2*jh/yl if tau>=0 else 2*jl/yh)
    return max(z1,z2)+tau*mu
def main():
    frontier=read(REG/"frontier.json");out=[]
    for o,d in frontier.items():
        for key,b in d.items():
            box=[tuple(map(F,a)) for a in b];data=jbox(box);ds=tuple(map(float,data))
            s=minimize_scalar(lambda t:bound(ds,t),method="bounded",bounds=(-1,1))
            lam=F(float(s.x)).limit_denominator(10**7);v=bound(data,lam);out.append((v,key,lam))
    out.sort()
    result=dict(count=len(out),closed=sum(v<0 for v,k,l in out),smallest=[(k,str(s),str(l)) for s,k,l in out[:12]],largest=str(out[-1][0]),
                proofs=[(k,str(s),str(l)) for s,k,l in out if s<0])
    (D/"degree_envelope_scan.json").write_text(json.dumps(result,indent=2),encoding="utf-8")
    print("CLOSED SCALAR",result["closed"],float(out[0][0]),out[0][1],flush=True)
if __name__=="__main__":main()

