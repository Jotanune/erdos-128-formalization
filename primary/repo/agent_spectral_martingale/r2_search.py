import os
for var in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[var]="3"
from r2_adversary import *
from itertools import combinations
bank={r["name"]:r for r in oldrows()}
def induced(r,ids):
    ix={v:i for i,v in enumerate(ids)}
    return dict(name=r["name"],units=[r["units"][i] for i in ids],edges=sorted(tuple(sorted((ix[i],ix[j]))) for i,j in r["edges"] if i in ix and j in ix))
def seed(k,rng):
    if k<=3:r=bank[["Petersen","Grotzsch379","g180","Clebsch"][k]]
    elif k==4:r=induced(bank["Higman_Sims"],sorted(rng.choice(100,40,replace=False)))
    elif k==5:
        r=dict(name="C5_bridge_Kab",units=[96]*5+[12]*20,edges=bank["C5"]["edges"]+[[5+i,15+j] for i in range(10) for j in range(10)]+[[0,5]])
    elif k==6:
        r=dict(name="bimodal40",units=[25 if i%5==0 else 2 for i in range(40)],edges=[[i,j] for i,j in combinations(range(40),2) if (j-i)%5 in [1,4]])
    else:r=bank["g340"]
    w=np.array(r["units"]);return dict(name=r["name"],units=np.maximum(1,np.rint(300*w/max(w))).astype(int).tolist(),edges=[list(e) for e in r["edges"]])
def mutate(row,k,rng):
    w=row["units"][:];n=len(w);E=set(map(tuple,row["edges"]))
    if k%4!=3:
        i=int(rng.integers(n));w[i]=min(3000,max(1,w[i]+int(rng.choice([-1,1]))*max(1,round(w[i]*rng.uniform(.005,.45)))))
    if k%4>=2:
        if E and rng.random()<.8:E.remove(sorted(E)[rng.integers(len(E))])
        for a,b in (sorted(rng.choice(n,2,replace=False).tolist()) for _ in range(50)):
            if (a,b) not in E and not any(tuple(sorted((a,j))) in E and tuple(sorted((b,j))) in E for j in range(n)):
                E.add((a,b));break
    return dict(name=row["name"],units=w,edges=sorted(E))
def digest(r):return hashlib.sha256(json.dumps([r["units"],sorted(map(list,r["edges"]))],separators=(",",":")).encode()).hexdigest()
def search():
    done=set();dest="r2_search.jsonl"
    if (P/dest).exists(): done={(a["target"],a["chain"],a["k"]) for a in map(json.loads,(P/dest).read_text().splitlines())}
    for it,key in enumerate(KEYS):
        for chain in range(8):
            if (key,chain,49) in done:continue
            rng=np.random.default_rng(97000+it*100+chain)
            row=seed(chain,rng);anneal_seed=55000+it*10+chain
            cur=Model(row).evaluate(6,anneal_seed,False)
            for k in range(50):
                nxt=mutate(row,k,rng);val=Model(nxt).evaluate(6,anneal_seed,False)
                diff=score(val[key])-score(cur[key])
                accept=diff>=0 or rng.random()<math.exp(max(-500,diff/(.001*(1.02-k/50))))
                if accept:row,cur=nxt,val
                if (key,chain,k) not in done:append(dest,dict(target=key,chain=chain,k=k,accepted=accept,id=digest(nxt),row=nxt,result=val))
def audit():
    tests=[json.loads(s) for s in (P/"r2_search.jsonl").read_text().splitlines()]
    assert len(tests)==2000
    worst={}
    for key in KEYS:
        for record in sorted(tests,key=lambda t:-score(t["result"][key])):
            worst.setdefault(key,{})[record["id"]]=record
            if len(worst[key])==10:break
    hold={}
    for key in KEYS:
        for id,t in worst[key].items():
            if id not in hold:
                row=dict(t["row"],name="adv_"+id[:10])
                hold[id]=dict(row=row,result=Model(row).evaluate(128,int(id[:8],16)),selected=[])
            hold[id]["selected"].append(key)
    for k in (0,1,2):
        r=bank["Higman_Sims"];r=dict(r,name="HS_pert_"+str(k),units=[100+(i%7==k)*(1+9*k) for i in range(100)])
        hold[digest(r)]=dict(row=r,result=Model(r).evaluate(128,6300+k),selected=["HS perturb"])
    (P/"r2_holdout.json").write_text(json.dumps(hold,separators=(",",":")))
if __name__=="__main__":
    search()
    audit()
