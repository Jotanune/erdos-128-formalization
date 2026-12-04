from independent_offers import *
import importlib.util
sp=importlib.util.spec_from_file_location('c2_physical_gate_independent',BASE/'physical_gate.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m);named,true_beta,energy=m.named,m.true_beta,m.energy
def main():
    report=[]
    for name,G in named().items():
        n=len(G)
        for caps in ([1]*n,[1+(3*i+2)%7 for i in range(n)]):
            w=[F(z,sum(caps)) for z in caps];bt=true_beta(G,caps);P=energy(G,w,range(n))
            nb=[sum(1<<j for j in range(n) if G[i][j]) for i in range(n)];ind=[0];mins={}
            for i,adj in enumerate(nb):ind+= [s|(1<<i) for s in ind if not s&adj]
            count=0
            for mask in ind:
                A=[j for j in range(n) if mask>>j&1];U=[j for j in range(n) if not mask>>j&1]
                a=sum((w[i] for i in A),F(0));h=1-2*a;m=1-a;e=energy(G,w,U)
                if h<0:assert bt==0;continue
                q=[1,h,h*h,2*e,2*h*P,2*h*h*e,h*h*m*m,h**3,h**4]
                for k,v in rules(bt).items():
                    sl=sum(x*z for x,z in zip(q,v));assert sl>=0,(name,mask,k,sl)
                    mins[k]=min(sl,mins.get(k,sl))
                count+=1
            report.append(dict(graph=name,weights=caps,subsets=count,true_beta=bt,minimum=mins))
    out("independent_gate.json",report)
    print("gate",sum(x["subsets"] for x in report))
if __name__=="__main__":main()

