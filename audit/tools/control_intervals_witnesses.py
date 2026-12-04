"""Exact replay of the eight physical intervals in the public control table."""
from fractions import Fraction as F
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import zipfile

for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"

import numpy as np
from window_controls_witnesses import banks, lines, ROOT, SP, digest, require

S=10**7
TABLE=ROOT/"main_paper/en/anc/controls.csv"
PRIMARY=("bank.json","r2_bank.jsonl","r2_embedding.jsonl","r2_sdp_bounds.jsonl",
         "r2_gram_witnesses.zip","r2_sdp_bounds.py")
NAMES=("m28","m30","Kalbfleisch35","Exoo46","hoffman_singleton","Mesner","F5_4_S120","F5_4_S118")

def positive_half(units, edges, alloc, budget):
    w=[F(v,sum(units)) for v in units]
    require(len(alloc)==len(w) and all(0<=a<=v for a,v in zip(alloc,w)) and sum(alloc)==F(1,2),"half")
    price=lambda f:sum(f[i]*f[j] for i,j in edges)
    other=[a-b for a,b in zip(w,alloc)]
    fee=price(alloc); rev=price(other)
    if rev<fee: fee,alloc=rev,other
    require(fee==budget,"physical upper")
    return alloc

def upper(name,units,edges,bank,emb,P,pub):
    budget=F(pub["high"]); N=sum(units)
    if name=="m30":
        # The old recording contains the exact bill, but omitted its allocation.
        # The following fixed integer projection of its stored primal factor gives
        # a tight shore after a single saturated transfer. No solver or search.
        coeff=(-1,-1,-1,-1,-1,1,0,-1)
        require(P.shape==(30,8) and max(abs(int(P.min())),abs(int(P.max())))*8<2**63,"m30 matrix")
        proj=(P@coeff).tolist();x=[0]*30;rem=N
        for j in sorted(range(30),key=lambda j:(proj[j],j)):
            x[j]=min(rem,2*units[j]);rem-=x[j]
        transfer=min(x[21],2*units[3]-x[3]);require(transfer==396,"m30 transfer")
        x[21]-=transfer;x[3]+=transfer
        require(F(emb["rounded"]["after_gstar"])==budget,"archive m30")
        a=[F(v,2*N) for v in x]; origin="integer projection of archived primal Gram and one capped transfer"
    elif name=="Kalbfleisch35":
        z=[F(v,10**8) for v in emb["multimode"]["field"]];w=[F(v,N) for v in units]
        mu=sum(a*b for a,b in zip(w,z))
        if mu<0:z=[-v for v in z];mu=-mu
        a=[x*(1+u)/(2*(1+mu)) for x,u in zip(w,z)]
        require(F(emb["multimode"]["energy"])==budget,"multimode")
        origin="archived rational multimode field"
    else:
        matches=[i for i,k in enumerate(("Gstar","H1star","H1G1")) if F(bank[k])==budget]
        require(bool(matches),"bank upper")
        a=[F(v,2*N) for v in bank["witnesses"][matches[0]]]
        origin="archived bank witness "+str(matches[0])
    return positive_half(units,edges,a,budget),origin

def gram_audit(units,edges,H,P):
    n=len(units);N=sum(units); cs=2*N*N
    require(H.dtype==P.dtype==np.dtype("int64") and H.shape==(n,n) and P.shape[0]==n,"matrix types")
    hm=max(abs(int(H.min())),abs(int(H.max())))
    pm=max(abs(int(P.min())),abs(int(P.max())))
    require(n*hm**2<2**63 and P.shape[1]*pm**2<2**63,
            "exact int64 products")
    G=H@H.T; E=set(map(tuple,edges));res=[]
    trace=sum(int(G[i,i]) for i in range(n))
    price=sum(units[i]*units[j] for i,j in E)
    for i in range(n):
        er=0
        for j in range(n):
            if i==j:continue
            base=units[i]*units[j]*S*S if (min(i,j),max(i,j)) in E else 0
            er+=abs(base-cs*int(G[i,j]))
        res.append(er)
    deg=[0]*n
    for i,j in E:deg[i]+=units[j];deg[j]+=units[i]
    sm=0
    for i in sorted(range(n),key=lambda i:(deg[i],i)):
        sm+=units[i]
        if 2*sm>=N:med=deg[i];break
    L=F(sum(m*abs(d-med) for m,d in zip(units,deg)),2*N*N)
    lo=max(F(),F(price,N*N)-F(trace*cs+sum(res),cs*S*S))
    PP=P@P.T
    require(all(int(v)<=S*S for v in np.diag(PP)),"primal diagonal slack")
    hi=F(sum(units[i]*units[j]*(S*S+int(PP[i,j])) for i,j in E),N*N*S*S)
    return dict(q_lower=str(lo),q_upper=str(hi),L=str(L),median_units=med,
                edge_units=price,dimension=n,total_units=N,gram_trace=trace,damage_by_row=res)

def audit():
    with TABLE.open(encoding="utf-8-sig",newline="") as f:pub={r["name"]:r for r in csv.DictReader(f) if not r["exact"]}
    require(tuple(pub)==NAMES,"identities of eight interval rows")
    graphs={r["name"]:r for r in banks()};bank={r["name"]:r for r in lines("r2_bank.jsonl")}
    embedding={r["name"]:r for r in lines("r2_embedding.jsonl")};ids={r["id"]:r for r in lines("r2_sdp_bounds.jsonl")}
    verified={}
    with zipfile.ZipFile(SP/"r2_gram_witnesses.zip") as z:
        for name,r in pub.items():
            graph=graphs[name];units=graph["units"];edges=graph["edges"];id=graph["sha256"]
            row=ids[id]
            require(id==hashlib.sha256(json.dumps([units,sorted(map(list,edges))],separators=(",",":")).encode()).hexdigest()
                    and row["name"]==name,"matrix index")
            require(len(set(map(tuple,edges)))==len(edges) and all(0<=i<j<len(units) for i,j in edges),"simple graph")
            neighborhoods=[0]*len(units)
            for i,j in edges:
                neighborhoods[i]|=1<<j
                neighborhoods[j]|=1<<i
            require(all(neighborhoods[i]&neighborhoods[j]==0 for i,j in edges),"triangle-free")
            with io.BytesIO(z.read(id)) as buf:
                member_sha=hashlib.sha256(buf.getvalue()).hexdigest()
                with np.load(buf,allow_pickle=False) as ar:
                    P,H=ar["P"],ar["H"]
                    replay=gram_audit(units,edges,H,P)
                    alloc,origin=upper(name,units,edges,bank[name],embedding[name],P,r)
            q,hi,L=map(F,(replay["q_lower"],replay["q_upper"],replay["L"]))
            require(q==F(row["lo"])==4*F(r["qlo4"]) and hi==F(row["hi"])==4*F(r["qhi4"]),"Gram endpoints")
            require(L==F(r["L"])==F(bank[name]["L"]) and max(F(),q/4-L/2)==F(r["low"]),"published lower")
            require(F(r["low"])<=F(r["high"]),"interval order")
            verified[name]=dict(**replay,physical_lower=r["low"],physical_upper=r["high"],
                graph_id=id,member_sha256=member_sha,upper_origin=origin,half=[str(x) for x in alloc])
    return {"schema":1,"count":len(verified),"public_table_sha256":digest(TABLE),
            "primary_sha256":{n:digest(SP/n) for n in PRIMARY},"controls":verified}

if __name__=="__main__":
    result=audit()
    (ROOT/"build/control-intervals-rational.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print("Both rational endpoints of all eight physical intervals reproduced.")
