"""Reproduce the 42 fixed-window certificates and construct their actual rational halves."""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parents[1]
SP=ROOT.parent/"agent_spectral_martingale"
T=F(49,2000)
LIMIT=F(3,125)
def require(cond,where):
    if not cond: raise ValueError(where)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(n):return json.loads((SP/n).read_bytes())
def lines(n):return [json.loads(l) for l in (SP/n).read_text('utf-8-sig').splitlines() if l.strip()]
def energy(edges,w):return sum((w[i]*w[j] for i,j in edges),F(0))
def banks():
    bank=load("bank.json")
    bank += [dict(name="C5plusK2",units=[8]*5+[5,5],edges=[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6]]),
             dict(load("search.json")["winners"]["clip"]["row"],name="star10_winner")]
    require(len(bank)==len({r["name"] for r in bank})==70,"source bank")
    return bank

def residual_halves(w,sites):
    # Replay the archived extremal-site enumeration on the actual residual (at most eight sites).
    # All but possibly one residual coordinate are at their endpoints.
    R=[i for i in range(len(w)) if i not in sites]
    require(len(R)<=8,"unexpected residual size")
    if not R:yield [F(0)]*len(w);return
    target=sum(w[i] for i in R)/2
    for m in range(1<<len(R)):
        full={i for j,i in enumerate(R) if m>>j&1}
        remain=target-sum(w[i] for i in full)
        if remain<0:continue
        for p in ([-1] if remain==0 else [i for i in R if i not in full and remain<=w[i]]):
            yield [w[i] if i in full else remain if i==p else F(0) for i in range(len(w))]

def mode(row,field):
    w=row["weights"];edges=row["edges"];u=[F(a,10**8) for a in field];m=sum(a*b for a,b in zip(w,u,strict=True))
    require(len(u)==len(w) and all(-1<=v<=1 for v in u),"field")
    sign=1 if m>=0 else -1;m=abs(m);raw=[a*(1+sign*b)/(2*(1+m)) for a,b in zip(w,u)]
    p=energy(edges,w);z=energy(edges,[a*b for a,b in zip(w,u)])
    bound=(2*(p+z)+4*p*m)/(8*(1+m)**2)
    f,comp=min([(raw,False),([a-b for a,b in zip(w,raw)],True)],key=lambda pair:energy(edges,pair[0]))
    return dict(bound=bound,f=f,r=[],comp=comp,kind="scale",levels=None)

def shore(row,S,B,half):
    w=row["weights"];edges=row["edges"];S=set(S);B=set(B);R=set(range(len(w)))-S
    s=sum(w[i] for i in S);b=sum(w[i] for i in B);k=s/(2*b)
    require(B<=S and b>0 and s<=2*b,"shore")
    cap=[w[i] if i in R else F(0) for i in range(len(w))]
    on=[k*w[i] if i in B else F(0) for i in range(len(w))]
    e=sum((w[i]*w[j] for i,j in edges if i in B and j in B),F(0))
    c=sum((w[i]*w[j] for i,j in edges if i in B and j in R or j in B and i in R),F(0))
    target=T*(1-s)**2;bound=target+k*k*e+k*c/(2 if half else 1)
    if half:
        deg=[sum((w[j] if i==v and j in R else w[i] if j==v and i in R else 0 for i,j in edges),F(0)) for v in R]
        require(len(set(deg))<=1,"regular residual")
    candidates=[]
    for r in residual_halves(w,S):
        if energy(edges,r)>target:continue
        for comp in ([False,True] if half else [False]):
            residual=[a-v for a,v in zip(cap,r)] if comp else r
            if comp:require(energy(edges,r)==energy(edges,residual),"residual complement")
            f=[a+v for a,v in zip(on,residual)]
            candidates.append((energy(edges,f),f,r,comp))
    require(candidates,"empty residual half")
    cost,f,r,comp=min(candidates)
    return dict(bound=bound,f=f,r=r,comp=comp,kind="half-cross" if half else "shore",
        levels=dict(s=str(s),b=str(b),k=str(k),sites=sorted(S),side=sorted(B),residual_sites=sorted(R),e=str(e),c=str(c),
                    residual_budget=str(target),residual_cost=str(energy(edges,r))))

def witnesses():
    fixed=load("r3_window.json");known={r["name"]:r for r in fixed};fields={r["name"]:r for r in lines("r2_regimes.jsonl")}
    sweep={r["name"]:r for r in lines("r2_sweep.jsonl")};out=[];anatomy=load("r3_anatomy.json")
    rawLean=(SP/"lean/R3_Window.lean").read_text("utf8")
    for record in banks():
        units=record["units"];w=[F(v,sum(units)) for v in units];edges=record["edges"];rho=2*energy(edges,w)
        if not F(2486,10000)<=rho<=F(3197,10000):continue
        i=len(out);n=record["name"];ref=known[n];g=dict(weights=w,edges=edges)
        masks=[sum(1<<j if h==v else 1<<h for h,j in edges if v in (h,j)) for v in range(len(w))]
        arr=lambda vs:"#["+ ",".join(map(str,vs))+"]"
        data="⟨"+arr(units)+","+arr(masks)+"⟩"
        if ref["mode"]:
            field=fields[n]["field"];case=mode(g,field);cert=".mode "+arr(field)
        else:
            if ref["half"]:
                level=next(z for z in anatomy["levels"] if len(z["R"])==8);S=[i for i in range(len(w)) if i not in level["R"]]
                B=level["shores"][0]["B"]
            else:S,B=sweep[n]["sweep"][2:4]
            case=shore(g,S,B,ref["half"]);cert=f".shore {sum(1<<i for i in S)} {sum(1<<i for i in B)} {str(ref['half']).lower()}"
        require(f"def row{i} : Graph × Cert := ({data},{cert}) -- {n}" in rawLean,"archived Lean record "+n)
        require(n==fixed[i]["name"] and rho==F(ref["density"]) and case["bound"]==F(ref["value"])<LIMIT,"bound "+n)
        f=case["f"];cost=energy(edges,f)
        require(sum(f)==F(1,2) and all(0<=a<=v for a,v in zip(f,w,strict=True)) and cost<=case["bound"],"physical "+n)
        case.update(index=i,name=n,density=rho,cost=cost);out.append(case)
    require(len(out)==42 and sum(r["bound"]<=F(1,50) for r in out)==31,"fixed bank scope")
    return out

def num(x):
    v=F(x)
    return str(v) if v.denominator==1 and v>=0 else "("+str(v)+")"
def vec(v):return "#["+",".join(map(num,v))+"]"

def render(rows):
    ns='SparseHalfSuite.CriticalControls'
    header=['import Main_WindowControlsBridge','namespace '+ns,'set_option maxHeartbeats 0','set_option maxRecDepth 100000']
    decl=[]
    for x in rows:
        i=x['index'];nm=f'control{i:02d}';decl.append(nm)
        header.append(f'def {nm} : Record := ⟨R3WindowData.row{i},{num(x["bound"])},{vec(x["f"])},{vec(x["r"])},{str(x["comp"]).lower()}⟩')
    block=rows[0]['index']
    header += [f'def group{block:02d} : List Record := ['+','.join(decl)+']',
        f'theorem verifies{block:02d} : group{block:02d}.all validRecord=true := by decide +kernel',
        f'#print axioms {ns}.verifies{block:02d}','end '+ns]
    return '\n'.join(header)+'\n'

STOPS=[3,6,9,10,11,12,13,14,18,22,26,30,34,38,42]
def blocks(data):
    start=0
    for end in STOPS:
        yield data[start:end]
        start=end

def generate():
    data=witnesses()
    for block in blocks(data):
        dest=ROOT/'lean_suite'/f'Main_WindowControlsGroup{block[0]["index"]:02d}.lean'
        s=render(block)
        if not dest.is_file() or dest.read_text('utf8')!=s:dest.write_text(s,'utf8',newline='\n')

if __name__=="__main__":
    import sys
    for r in witnesses():print(r["index"],r["name"],r["kind"],r["bound"],r["cost"])
    if "--generate" in sys.argv:generate()
