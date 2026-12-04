from common import *
sys.path.insert(0,str(D.parent/"structural"))
from verify_structural import named,true_beta
from separation import candidates
def run():
    report={};tiers=rd("separation.json")["scan"]["True"];start=time.monotonic()
    for name,G in named().items():
        n=len(G);rec=[];A=np.array(G,dtype=int)
        for caps in ([1]*n,[1+(3*i+2)%7 for i in range(n)]):
            b=true_beta(G,caps);w=[F(k,sum(caps)) for k in caps]
            total=0;worst={law:None for law in ("center","proportional")};g=graphs()
            for t,ti,ta in types():
                vp=masks(ta);rows=[d for d in tiers if d["t"]==t and d["ti"]==ti];pairs=list(itertools.combinations(range(t),2))
                matched=0
                for roots in itertools.permutations(range(n),t):
                    if any(G[roots[i]][roots[j]]!=ta[i][j] for i,j in pairs):continue
                    att=[vp.index(sum(G[rr][v]<<l for l,rr in enumerate(roots))) for v in range(n)];matched+=1
                    for row in rows:
                        I,J=row["I"],row["J"];sides=[0 if I>>k&1 else 1 if J>>k&1 else 2 for k in att];al,ga=map(F,(row["alpha"],row["gamma"]))
                        cs=np.asarray([sum((v for a,v in zip(sides,w) if a==i),F(0)) for i in (0,1,2)],dtype=object)
                        a,d,r=cs;t0=F(1,2)-al*a-ga*d
                        if not 0<=t0<=r:continue
                        F0=np.array([al,ga,0],dtype=object);rr=np.array([0,0,1],dtype=object)
                        ff=F0 if row["sign"]=="p" else 1-F0; h=1 if row["sign"]=="p" else -1
                        energy=np.zeros((3,3),dtype=object)
                        for i,j in itertools.combinations(range(n),2):
                            if G[i][j]:energy[sides[i],sides[j]]+=w[i]*w[j]/2;energy[sides[j],sides[i]]+=w[i]*w[j]/2
                        assert energy[0,0]==energy[1,1]==0
                        eb=ff@energy@ff;cross=2*h*(ff@energy@rr)
                        for key,sl in (("center",(eb-b)*r+cross*t0+C*t0**3),("proportional",(eb-b)*r**2+cross*t0*r+energy[2,2]*t0**2)):
                            assert sl>=0,(name,t,ti,roots,row,sl)
                            worst[key]=sl if worst[key] is None else min(worst[key],sl)
                        total+=1
                    if matched>=3:break
            rec.append(dict(caps=caps,b=str(b),tests=total,slacks=worst))
        report[name]=rec;print(name,rec[0]["tests"],rec[1]["tests"],flush=True)
    write("physical_gate.json",dict(seconds=time.monotonic()-start,graphs=report))
if __name__=="__main__":run()
