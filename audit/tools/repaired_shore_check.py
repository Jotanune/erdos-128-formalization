"""Reproduce the 17 levels, both orientations and the optimal residual median from the primary data."""
import re
from fractions import Fraction as F
from census import OUT, SP, read, sha

MODULES=["Main_RepairedShoreLevels","Main_RepairedShorePrices","Main_RepairedShoreReal",
         "Main_RepairedShoreTable","Main_RepairedShoreComplete","Main_RepairedShoreOrientation"]
NS="SparseHalfSuite.RepairedPhysical."

def rational_rows():
    path=SP/"r4_repair_cert.json"
    d=read(path);r=d["row"];u=r["units"];N=sum(u);edges={tuple(t) for t in r["edges"]}
    assert len(u)==18 and N==574 and all(0<=i<j<18 for i,j in edges)
    v=d["proposal"]["trial"];a=[F(int(z)*N,(2**320)*w) for z,w in zip(v,u)];order=d["order"]
    assert sorted(order)==list(range(18)) and order[:2]==[16,17] and a[16]==a[17] and all(a)
    assert all(abs(a[order[j]])>abs(a[order[j+1]]) for j in range(1,17))
    assert read(SP/"r4_delivery.json")["artifacts"][path.name]==sha(path)
    archived={(frozenset(s),frozenset(b)):(F(value),F(L)) for value,s,b,L in d["levels"]}
    table=[];seen=set()
    for k in range(17):
        S=set(order[:2+k]);R=set(range(18))-S
        deg=[sum(u[j] for j in R if tuple(sorted((i,j))) in edges) for i in range(18)]
        rr=sum(u[j] for j in R);s=N-rr
        med=next((m for m in sorted(set(deg[j] for j in R)) if 2*sum(u[j] for j in R if deg[j]<=m)>=rr),0)
        non_tied=sum(u[j]*(1 if deg[j]>med else -1 if deg[j]<med else 0) for j in R)
        tied=sum(u[j] for j in R if deg[j]==med)
        alpha=F(-non_tied,tied) if tied else F(0)
        spread=F(sum(u[j]*abs(deg[j]-med) for j in R),N*N)
        z=[F(u[i],N)*(1 if deg[i]>med else -1 if deg[i]<med else alpha) if i in R else F(0) for i in range(18)]
        assert sum(z)==0 and all(abs(z[i])<=F(u[i],N) for i in R) and sum(z[i]*F(deg[i]-med,N) for i in R)==spread
        for sign in (True,False):
            B={i for i in S if (a[i]>0)==sign};b=sum(u[j] for j in B)
            if b==0 or 2*b<s:continue
            t=F(s,2*b);e=F(sum(u[i]*u[j] for i,j in edges if i in B and j in B),N*N)
            cross=t*F(sum(u[i]*deg[i] for i in B),N*N)
            base=F(49,2000)*F(rr,N)**2+t*t*e
            old,half=base+cross,base+cross/2+spread/4
            index=(frozenset(S),frozenset(B))
            assert index in archived and archived[index]==(half,spread/2),(k,sign,archived.get(index),old,half,spread/2)
            seen.add(index)
            table.append(dict(rank=k,positive=sign,S=sorted(S),B=sorted(B),median=str(F(med,N)),
                              tie_slope=str(alpha),L=str(spread/2),old=str(old),half=str(half)))
    assert seen==set(archived) and len(table)==18
    first=min(table,key=lambda t:F(t["old"]));second=min(table,key=lambda t:F(t["half"]))
    assert first==second and (first["old"],first["half"],first["median"],first["L"])==(
        "4484721/164738000","4306971/164738000","78/287","3385/329476")
    assert d["shore"]==first["half"] and first["S"]==[5,6,16,17] and first["B"]==[16,17]
    return {"r4_repair_cert_sha256":sha(path),"levels":17,"admissible_pairs":18,"rows":table,"attainment":first}

def checked(modules=None):
    desk=OUT/"lean_suite"
    status=rational_rows()
    pins={}
    for n in MODULES:
        src=desk/(n+".lean");obj=src.with_suffix(".olean");pin=desk/"receipts"/(n+".json")
        d=read(pin)
        assert sha(src)==d["source"] and sha(obj)==d["olean"] and d["threads"]==1 and 0<d["seconds"]<d["timeout_seconds"]<=60
        assert "version 4.21.0," in d["version"] and not re.search(r"\b(?:sorry|admit|axiom|unsafe|implemented_by)\b",src.read_text(encoding="utf-8"))
        declarations={q:{t.strip() for t in (a or "").split(",") if t.strip()} for q,a in re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",d["output"],re.S)}
        assert set(declarations)==set(re.findall(r"^#print axioms ([\w.]+)$",src.read_text(encoding="utf-8"),re.M))
        assert all(ax<={"propext","Classical.choice","Quot.sound"} for ax in declarations.values())
        for dep,h in d["local_import_sha256"].items(): assert sha(desk/(dep+".olean"))==h
        pins[n]=dict(source=sha(src),olean=sha(obj),receipt=sha(pin),declarations=sorted(declarations))
        if modules is not None:
            v=modules[n];assert (v["source"],v["olean"],v["receipt_sha256"],v["declarations"])==(sha(src),sha(obj),sha(pin),sorted(declarations))
    assert NS+"modal_shore_minima" in pins[MODULES[-1]]["declarations"]
    status.update(modules=pins,terminal=NS+"modal_shore_minima",ordinary=NS+"shore_minima")
    return status

if __name__=="__main__":
    d=checked()
    print(d["levels"],d["admissible_pairs"],d["attainment"]["half"],d["attainment"]["old"],d["terminal"])
