from exchange import *
from rational_gate import exactvec
def keyvec(name,base,ex):
    i,s,t,a,b,tau=name
    arr,d=exactvec(base,ex,i,s,t,(F(a),F(b)),F(tau))
    return np.array([F(int(v),d) for v in arr],dtype=object)
def rows(b,mode="full"):
    base,ex=decks()
    for i,rt in enumerate(ROOTS):
        for p in policies(b):
            a,c=map(float,p);v=np.array([a*a,a*c,c*c])
            bb=(v@base[i,3:]/2-4*float(B)*(v@base[i,:3]))
            linear=a*ex[i,:,:,0]+c*ex[i,:,:,1]
            for s,(cs,ss) in enumerate(RULES):
                for t,(ct,st) in enumerate(RULES):
                    if s==t:continue
                    if mode=="small" and (i not in (2,3,7,0) or ss not in (0,1) or st not in (0,1)):continue
                    h=min((min(p) if cs==2 else p[cs])/cap(ct,st,rt,M),
                          (1-max(p) if ct==2 else 1-p[ct])/cap(cs,ss,rt,M))
                    if h:
                        v0=(bb+float(h)*linear[s,t]-float(h)**2*ex[i,s,t,2])/720
                        yield (i,s,t,str(p[0]),str(p[1]),str(h)),v0

