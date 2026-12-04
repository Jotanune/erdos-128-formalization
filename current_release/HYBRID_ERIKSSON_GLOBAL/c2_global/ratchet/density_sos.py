from density_moments import *
def product(*polys):
    c=[F(1)]
    for p in polys:
        v=[F(0)]*(len(c)+len(p)-1)
        for i,k in enumerate(c):
            for j,x in enumerate(p):v[i+j]+=k*x
        c=v
    return c
@lru_cache(None)
def tables():return [host_moments(A) for A in graphs()[8][1]]
def regenerate(z,l,h,kind):
    factors={"upper":[[h,-1]],"lower":[[-l,1]],"both":[[-l,1],[h,-1]],"up_rho":[[0,1],[h,-1]],"lo_rho":[[0,1],[-l,1]]}
    c=product(*factors[kind],[-z,1],[-z,1])
    v=[sum(x*y for x,y in zip(c,t)) for t in tables()];d=math.lcm(*(x.denominator for x in v))
    return f"DSOS_{kind}_{z}",np.array([int(x*d) for x in v],dtype=object),d
def inspect_last():
    p=[F(str(w)) for w in np.load(OUT/"c3w240c_primal.npz")["primal"]];n=sum(p);m=[sum(x*t[j] for x,t in zip(p,tables()))/n for j in range(5)]
    l=F(1243,5000);h=F(3197,10000);rec=[]
    for kind,f in {"upper":[h,-1],"lower":[-l,1],"both":product([-l,1],[h,-1]),"up_rho":[0,h,-1],"lo_rho":[0,-l,1]}.items():
        g=[sum(x*m[i+j] for i,x in enumerate(f)) for j in range(3)]
        if g[0]<=0:continue
        z=(g[1]/g[0]).limit_denominator(10000);k,v,d=regenerate(z,l,h,kind);margin=sum(x*int(y) for x,y in zip(p,v))/(n*d)
        rec.append(dict(kind=kind,z=str(z),margin=str(margin),display=float(margin),name=k,den=d,num=list(map(int,v))))
    out("density_sos_probe.json",rec);print([(j["kind"],j["z"],j["display"]) for j in rec])
if __name__=="__main__":inspect_last()

