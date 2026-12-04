"""Transcribe the 60 ordinary exact controls, their integer occupations and search orders."""
import csv
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from census import OUT, SP, read, sha
from census_physical import array, positive_graph

BOOK=OUT/"build/control-extrema-fields.json"
PRIMARY=("bank.json","search.json","r2_embedding.jsonl","r2_benchmarks.json","r2_bank.jsonl","potential.json","r2_adversary.py")
CSV=OUT/"main_paper/en/anc/controls.csv"
ROWS="SparseHalfSuite.ControlExtrema."
SOURCE=OUT/"lean_suite/Main_ControlExtremaBatchData.lean"

def occupied(r,need):
    """Enumerate all saturated subsets in blocks and retrieve one exact extreme half."""
    u=np.array(r["units"],dtype=np.int64)
    N=int(u.sum());n=len(u)
    assert 8*N*N<2**63 and n<=23
    adj=np.zeros((n,n),dtype=np.int64)
    for i,j in r["edges"]:adj[i,j]=adj[j,i]=1
    k=min(14,n);low=np.arange(1<<k);idx=np.arange(n)
    inc=2*u[:k,None]*((low>>idx[:k,None])&1)
    subtotal=inc.sum(axis=0);p0=adj[:,:k]@inc;e0=np.sum(inc*p0[:k],axis=0)//2
    for top in range(1<<(n-k)):
        h=np.array([((top>>i)&1)*2*u[k+i] for i in range(n-k)],dtype=np.int64)
        offset=adj[:,k:]@h
        ev=e0+h@p0[k:]+int(h@offset[k:])//2
        rem=N-(subtotal+h.sum());masks=low+(top<<k)
        for j in range(n):
            sel=(rem>=0)&(rem<=2*u[j])&(((masks>>j)&1)==0)&(ev+rem*(p0[j]+offset[j])==need)
            hit=np.flatnonzero(sel)
            if hit.size:
                at=int(hit[0]);mask=int(masks[at])
                x=[int(2*u[i]*((mask>>i)&1)) for i in range(n)];x[j]+=int(rem[at])
                return x,dict(method="saturated subsets",pivot=j,mask=mask)
    raise ValueError(f"{r['name']} has no such integer occupation")

def sources():
    cases=list(csv.DictReader(CSV.read_text(encoding="utf-8-sig").splitlines()))
    assert len(cases)==70 and [i for i,t in enumerate(cases) if t["exact"]]==list(range(60))+[66,67]
    assert [cases[i]["name"] for i in (66,67)]==["Higman_Sims","Wagner100"]
    bank={r["name"]:r for r in read(SP/"bank.json")}
    bank["star10_winner"]=dict(read(SP/"search.json")["winners"]["clip"]["row"],name="star10_winner")
    bank["C5plusK2"]=dict(name="C5plusK2",units=[8]*5+[5]*2,edges=[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6]])
    embeds={t["name"]:t for t in (json.loads(l) for l in (SP/"r2_embedding.jsonl").read_text(encoding="utf-8-sig").splitlines())}
    bench=read(SP/"r2_benchmarks.json")
    pots={r["name"]:r["doubled_half"] for r in read(SP/"potential.json") if r.get("doubled_half") is not None}
    policies={t["name"]:t["witnesses"] for t in (json.loads(l) for l in (SP/"r2_bank.jsonl").read_text(encoding="utf-8-sig").splitlines())}
    return cases,bank,embeds,bench,pots,policies

def order_for(r,p,mode=0):
    u=r["units"];m=r["masks"];n=len(u);picked=[];left=set(range(n))-{p}
    if mode==1:return sorted(left,key=lambda j:(-u[j],-m[j].bit_count(),j))
    if mode==2:return sorted(left,key=lambda j:(-sum(u[k] for k in range(n) if (m[j]>>k)&1)*u[j],j))
    while left:
        def score(j):
            total=sum(u[k] for k in left if (m[j]>>k)&1)
            known=sum(u[k] for k in picked if (m[j]>>k)&1)
            return (-u[j]*(total+2*known),-u[j],j)
        j=min(left,key=score);picked.append(j);left.remove(j)
    return picked

def product(r,x):return sum(x[i]*x[j] for i,j in r["edges"])

def fields():
    cases,bank,embeds,bench,pots,policies=sources();out=[]
    for i,t in enumerate(cases[:60]):
        name=t["name"];r=bank[name];u=r["units"];n=len(u);N=sum(u);m=positive_graph(r);b=Fraction(t["exact"])
        assert n==int(t["n"]) and b==Fraction(t["low"])==Fraction(t["high"])
        assert Fraction(2*sum(u[a]*u[z] for a,z in r["edges"]),N*N)==Fraction(t["rho"])
        if name in bench:assert Fraction(bench[name]["exact"][0])==b
        if name in embeds and embeds[name].get("exact"):assert Fraction(embeds[name]["exact"][0])==b
        target=4*N*N*b;assert target.denominator==1;need=int(target)
        choices=[(x,dict(method="archived policy",choice=j)) for j,x in enumerate(policies.get(name,[]))]
        if name in pots:choices.append((pots[name],dict(method="archived static half")))
        for x,e in choices:
            if len(x)==n and sum(x)==N and all(0<=a<=2*c for a,c in zip(x,u)) and product(r,x)==need:break
        else:x,e=occupied(r,need)
        assert len(x)==n and sum(x)==N and all(type(a) is int and 0<=a<=2*c for a,c in zip(x,u)) and product(r,x)==need
        f=dict(index=i,name=name,last=n-1,n=N,need=need,num=b.numerator,den=b.denominator,
               units=u,masks=m,occupation=x,origin=e,edges=len(r["edges"]))
        f["orders"]=[order_for(f,p) for p in range(n)]
        out.append(f)
    return out

def data_source(book):
    s=["import Main_ControlExtremaBatchFields","namespace SparseHalfSuite.ControlExtrema"]
    for r in book:
        nm=f"Fixed{r['index']:03}";s.extend(["namespace "+nm,
            "def data : TableRow := ⟨"+",".join(str(r[k]) for k in ("last","n","need","num","den"))+","+
            array(r["units"])+","+array(map(hex,r["masks"]))+","+array(r["occupation"])+","+
            array("["+",".join(map(str,x))+"]" for x in r["orders"])+"⟩","end "+nm])
    refs=[f"Fixed{r['index']:03}.data" for r in book]
    s+=["def fixedRows : Array TableRow := "+array(refs),"theorem fixedRows_count : fixedRows.size=60 := by decide +kernel",
        "end SparseHalfSuite.ControlExtrema","#print axioms SparseHalfSuite.ControlExtrema.fixedRows_count",""]
    return "\n".join(s)

def one_case(r):
    n=f"Fixed{r['index']:03}";ns=ROWS+n
    f=Fraction(r["num"],r["den"])
    return "\n".join(["import Main_ControlExtremaBatchData","namespace "+ns,"open SparseHalfSuite.ControlExtrema",
        "set_option maxHeartbeats 0","set_option maxRecDepth 8192","theorem certified : data.accepted=true := by decide +kernel",
        f"theorem exact_fraction : data.betaValue=({f.numerator}:ℝ)/{f.denominator} := TableRow.price_from_packet data certified",
        "end "+ns,"#print axioms "+ns+".certified","#print axioms "+ns+".exact_fraction",""])

def emit():
    book=fields();BOOK.write_bytes((json.dumps(book,indent=2)+"\n").encode())
    SOURCE.write_bytes(data_source(book).encode())
    for i in (6,): (SOURCE.parent/f"Main_ControlExtremaBatchCase{i:03}.lean").write_bytes(one_case(book[i]).encode())
    return book

GROUPS=(
 (0,1,2,3,4,5,7,9,25,34), (8,), (10,11,12), (13,), (14,15,16,17,18,19), (20,21),
 (22,23), (24,26), (27,), (28,29,30,31), (32,33,35,36,37,38), (39,40,41,42,43),
 (44,45,46,47), (48,49,50,51,52,53), (54,55,56,57,58))
PIVOTS=(tuple(range(1,10)),tuple(range(10,18)),tuple(range(18,23)))
KERNEL={0,1,2,3}
TERMINAL="Main_ControlExtremaBookOrdinary"
RECEIPT=OUT/"build/control-extrema-ordinary.json"

def module_cases(j):return f"Main_ControlExtremaBatchProof{j:03}"
def module_pivots(j):return f"Main_ControlExtremaBatchTail{j:03}"
def ns_cases(j):return ROWS+"Controls"+str(j)
def ns_pivots(j):return ROWS+"Last"+str(j)
def lit(ns):return "["+",".join(map(str,ns))+"]"

def check_source(i,pivots=False):
    if pivots:
        ns=ns_pivots(i)
        ids="def ids : List Fixed059.data.Sites := "+lit(PIVOTS[i])
        statement="ids.all Fixed059.data.pivot=true"
    else:
        ns=ns_cases(i)
        ids="def ids : List (Fin 60) := "+lit(GROUPS[i])
        statement="ids.all (fun i=>(fixedControl i).accepted)=true"
    tactic="decide +kernel" if not pivots and i in KERNEL else "native_decide"
    return "\n".join(["import Main_ControlExtremaBatchSelect","namespace "+ns,"open SparseHalfSuite.ControlExtrema",ids,
      "set_option maxHeartbeats 0","set_option maxRecDepth 8192",f"theorem checked : {statement} := by {tactic}",
      "end "+ns,"#print axioms "+ns+".checked",""])

def final_source():
    rid=[i for g in GROUPS for i in g]
    assert sorted(rid)==[i for i in range(59) if i!=6] and sorted(i for g in PIVOTS for i in g)==list(range(1,23))
    imp=["import "+module_cases(j) for j in range(len(GROUPS))]+["import "+module_pivots(j) for j in range(len(PIVOTS))]
    ls=imp+["import Main_ControlExtremaBatchPivot059_00","import Main_ControlExtremaBatchCase006",
            "namespace SparseHalfSuite.ControlExtrema","set_option maxRecDepth 8192",
            "set_option maxHeartbeats 3000000",
            "theorem last_parameters : Fixed059.data.param=true := by decide +kernel",
            "theorem last_pivots (j:Fixed059.data.Sites) : Fixed059.data.pivot j=true := by",
            "  change Fin (23) at j","  fin_cases j","  · exact Fixed059.pivot00"]
    for i in range(1,23):
        j=next(j for j,g in enumerate(PIVOTS) if i in g)
        ls.append(f"  · exact pivot_group_sound _ Last{j}.checked _ (by decide +kernel)")
    ls+=["theorem last_exact : Fixed059.data.betaValue=(5:ℝ)/288 :=",
         "  TableRow.price_from_pivots _ last_parameters last_pivots",
         "theorem fixed_costs (j : Fin 60) : (fixedControl j).betaValue=((fixedControl j).num:ℝ)/((fixedControl j).den:ℝ) := by",
         "  fin_cases j"]
    for i in range(60):
        if i==6:ls.append("  · exact Fixed006.exact_fraction")
        elif i==59:ls.append("  · exact last_exact")
        else:
            j=next(j for j,g in enumerate(GROUPS) if i in g)
            ls.append(f"  · exact TableRow.price_from_packet _ (group_sound Controls{j}.checked _ (by decide +kernel))")
    ls+=["end SparseHalfSuite.ControlExtrema"]+["#print axioms "+ROWS+n for n in ("last_parameters","last_pivots","last_exact","fixed_costs")]+[""]
    return "\n".join(ls)

def generated_sources(book):
    out={"Main_ControlExtremaBatchData":data_source(book),"Main_ControlExtremaBatchCase006":one_case(book[6])}
    out.update({module_cases(j):check_source(j) for j in range(len(GROUPS))})
    out.update({module_pivots(j):check_source(j,True) for j in range(len(PIVOTS))})
    out[TERMINAL]=final_source()
    return out

def write_sources():
    for name,s in generated_sources(read(BOOK)).items():
        target=SOURCE.parent/(name+".lean")
        if not target.is_file() or target.read_bytes()!=s.encode():target.write_bytes(s.encode())

def expected_axioms():
    sites={};down=set()
    for j in set(range(len(GROUPS)))-KERNEL:
        if (SOURCE.parent/"receipts"/(module_cases(j)+".json")).is_file():sites[module_cases(j)]=ns_cases(j)+".checked"
    for j in range(len(PIVOTS)):
        if (SOURCE.parent/"receipts"/(module_pivots(j)+".json")).is_file():sites[module_pivots(j)]=ns_pivots(j)+".checked"
    if (SOURCE.parent/"receipts"/(TERMINAL+".json")).is_file():
        down.update(ROWS+n for n in ("last_pivots","last_exact","fixed_costs"))
    return sites,down

def pilot_source():
    ns=ROWS+"Fixed059"
    return "\n".join(["import Main_ControlExtremaBatchData","namespace "+ns,"set_option maxHeartbeats 0",
                      "set_option maxRecDepth 8192","theorem pivot00 : data.pivot 0=true := by decide +kernel",
                      "end "+ns,"#print axioms "+ns+".pivot00",""])

def verified():
    import re
    book=fields()
    assert book==read(BOOK) and len(book)==60 and sum(r["last"]+1 for r in book)==920
    assert [r["index"] for r in book]==list(range(60))
    historical=read(SP/"r4_preservation.json")
    primary={n:sha(SP/n) for n in PRIMARY}
    assert all(historical[n]==h for n,h in primary.items())
    # The archived construction names both additional controls explicitly.
    constructor=(SP/"r2_adversary.py").read_text(encoding="utf-8-sig")
    assert 'dict(name="C5plusK2",units=[8]*5+[5,5],edges=[[0,1],[1,2],[2,3],[3,4],[0,4],[5,6]])' in constructor
    assert 'dict(read("search.json")["winners"]["clip"]["row"],name="star10_winner")' in constructor
    srcs=generated_sources(book)
    srcs["Main_ControlExtremaBatchPivot059_00"]=pilot_source()
    for name,expected in srcs.items():assert (SOURCE.parent/(name+".lean")).read_bytes()==expected.encode(),name
    names=["Main_ControlExtremaBatchFields","Main_ControlExtremaBatchSelect"]+list(srcs)
    sites,inherited=expected_axioms()
    assert sites==({module_cases(j):ns_cases(j)+".checked" for j in set(range(len(GROUPS)))-KERNEL}|
                   {module_pivots(j):ns_pivots(j)+".checked" for j in range(len(PIVOTS))})
    assert inherited=={ROWS+n for n in ("last_pivots","last_exact","fixed_costs")}
    closure={}
    for name in names:
        stem=SOURCE.parent;src=stem/(name+".lean");obj=src.with_suffix(".olean");pin=stem/"receipts"/(name+".json")
        d=read(pin)
        assert sha(src)==d["source"] and sha(obj)==d["olean"] and d["threads"]==1 and 0<d["seconds"]<d["timeout_seconds"]<=60
        assert "version 4.21.0," in d["version"] and not re.search(r"\b(?:sorry|admit|axiom|unsafe|implemented_by)\b",src.read_text(encoding="utf-8"))
        declarations={q:{t.strip() for t in (a or "").split(",") if t.strip()} for q,a in re.findall(r"'([\w.]+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",d["output"],re.S)}
        assert set(declarations)==set(re.findall(r"^#print axioms ([\w.]+)$",src.read_text(encoding="utf-8"),re.M))
        assert all(ax<={"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"} and
                   ("Lean.ofReduceBool" in ax)==(q in set(sites.values())|inherited) for q,ax in declarations.items())
        for dep,h in d["local_import_sha256"].items(): assert sha(stem/(dep+".olean"))==h
        closure[name]=dict(source=sha(src),olean=sha(obj),receipt=sha(pin),seconds=d["seconds"],declarations=sorted(declarations))
    assert closure[TERMINAL]["declarations"]==sorted(ROWS+n for n in ("last_parameters","last_pivots","last_exact","fixed_costs"))
    from collections import Counter
    methods=Counter(r["origin"]["method"] for r in book)
    assert methods=={"saturated subsets":5,"archived policy":54,"archived static half":1}
    cases=[dict(index=r["index"],name=r["name"],order=r["last"]+1,units_sum=r["n"],scaled_price=r["need"],
                beta=str(Fraction(r["num"],r["den"])),origin=r["origin"]) for r in book]
    measured=OUT/"build/control-extrema-kernel-n18.txt"
    assert "timed out after 60 seconds" in measured.read_text(encoding="utf-8") and "Main_ControlExtremaBatchProof008" in measured.read_text(encoding="utf-8")
    return dict(ordinary_controls=60,pivots=920,integer_witnesses=60,cases=cases,upper_origins=dict(methods),
                controls_sha256=sha(CSV),fields_sha256=sha(BOOK),primary_source_hashes=primary,
                scaled_price="edge-once numerator at 4 N^2",enumeration="All saturated sites except a marked partial pivot, with nonnegative cost and rational knapsack pruning.",
                kernel_calibration=dict(single_pivot_seconds=closure["Main_ControlExtremaBatchPivot059_00"]["seconds"],
                                        single_pivot_graph=book[59]["name"],single_pivot=0,
                                        kernel_timeout_seconds=60,kernel_timeout_graph=book[27]["name"],log_sha256=sha(measured)),
                numerical_sites=sites,terminal=ROWS+"fixed_costs",modules=closure)

def release(modules):
    result=verified()
    assert result==read(RECEIPT)
    for n,pin in result["modules"].items():
        actual=modules[n]
        assert (actual["source"],actual["olean"],actual["receipt_sha256"],actual["declarations"])==(pin["source"],pin["olean"],pin["receipt"],pin["declarations"])
    return result

if __name__=="__main__":
    if sys.argv[1:]==["emit"]:
        d=emit();write_sources();print(len(d),"exact controls; total vertices",sum(r["last"]+1 for r in d))
    elif sys.argv[1:]==["sources"]:write_sources()
    elif sys.argv[1:]==["receipt"]:
        r=verified();RECEIPT.write_bytes((json.dumps(r,indent=2,ensure_ascii=False)+"\n").encode())
        print("verified 60 physical beta equalities at all 920 pivots",sha(RECEIPT))
    elif sys.argv[1:]==["verify"]:
        assert verified()==read(RECEIPT);print("verified 60 physical beta equalities at all 920 pivots",sha(RECEIPT))
    else:raise SystemExit("use emit, sources, receipt or verify")
