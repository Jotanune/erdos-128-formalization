"""Recover the three cell-labelled one-site laws from the immutable rational row builder."""
import ast
import hashlib
import inspect
import json
from collections import deque
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from types import FunctionType, SimpleNamespace

ROOT=Path(__file__).resolve().parents[1]
AG=ROOT.parent/"agent_489_boxes"
GEN=ROOT.parent/".aporithm/research/COMPLETADO_02445_20261121/generador_02445.py"
ANNEX=ROOT/"main_paper/en/anc/site-laws.json"
PINS={
    "generador_02445.py":"4afd15dd93fdd7caa4dbecb75709af337579f42f2377611c9b5df872344e49b5",
    "round2_bern.py":"a3ee0baea570cfd1b2e11723204c072c741c432bd75a8228376718ab57ce00b0",
    "round2_twosides.py":"06d34eeeb10d7796e2c09f2fc1d4ce177db90cdae0c9e59ebc2b02fa03cbe4c3",
    "round2_edgecouple.py":"31f397661169ced7d338d883f7d8b20fe13b69dbd665042c3cbe5ee901931bdb",
    "round2_neighbor.py":"4bbd81daacd045e131f257f840cec99ad0cce2ee4ae5b210d54f5e566334111b",
    "round2_diagnose.py":"4f66b24d46491b070aca609e0e7c3963c924aa221cd5784c3080efa22b0c6262",
    "round2_atoms_6.json":"896be97260a91d46ca58b7041f291ee248a8649d14130deebf3b5a938996fc43",
    "round2_final_flow.json":"d7f104c458981a344e09bec5c2ca8bfb0ebacbb55fa35e9338abb9c12d3ea733",
    "site-laws.json":"efb57eb69bff1b79f0776c157b709b1b49f7ed2d92e9683d3e7e2ceab8e7009f",
}

def check(test,message):
    if not test: raise ValueError(message)

def read(path):
    data=path.read_bytes()
    check(hashlib.sha256(data).hexdigest()==PINS[path.name],str(path))
    return data

def pure(path,names,namespace,assignments=()):
    tree=ast.parse(read(path).decode("utf-8-sig"),filename=str(path))
    tree.body=[node for node in tree.body if
         isinstance(node,(ast.FunctionDef,ast.ClassDef)) and node.name in names or
         isinstance(node,ast.Assign) and len(node.targets)==1 and getattr(node.targets[0],"id","") in assignments]
    check(len(tree.body)==len(names)+len(assignments),path.name)
    exec(compile(tree,str(path),"exec"),namespace)
    return namespace

def row_builder():
    t=F(489,20000)
    g=SimpleNamespace()
    pure(GEN,{"Box","alpha_cap","psi_exact","box_params"},g.__dict__)
    g.__dict__.update(F=F,I_BCL=F(2,47),R_BCL=F(3197,10000))
    b=SimpleNamespace()
    b.__dict__.update(F=F,box=g.Box,g=g,T=t,A=g.alpha_cap(t))
    pure(AG/"round2_bern.py",{"poly","plus","scale","build_rows","hi","setup"},b.__dict__)
    env=dict(F=F,Bn=b,FunctionType=FunctionType,setup=b.setup,inspect=inspect,lru_cache=lru_cache)
    pure(AG/"round2_twosides.py",{"enriched_setup"},env)
    pure(AG/"round2_edgecouple.py",{"odd","tau_polys","sharpen"},env,{"ramp_specs","grid"})
    pure(AG/"round2_neighbor.py",{"controls","neighbour_setup"},env)
    return env["neighbour_setup"]

def reconstruct():
    builder=row_builder()
    read(AG/"round2_diagnose.py")
    laws=json.loads(read(ANNEX))
    archive=json.loads(read(AG/"round2_atoms_6.json")); flows=json.loads(read(AG/"round2_final_flow.json"))
    output=[]
    for index,(public,record,flow) in enumerate(zip(laws,archive,flows,strict=True)):
        law=record["point_box_lp"]
        check((record["parent"],record["leaf"],record["path"])==(flow["parent"],flow["leaf"],flow["path"]), "origin")
        check(public["atoms"]==law["atoms"] and public["box"]==record["box"] and public["rows"]==law["rows"] and
              public["mass_band"]==law["mass_band"] and public["minimum_row_slack"]==law["min_slack"],"public law")
        check(law["model"]=="box_envelope_true_site_positions" and law["N"]==6 and law["neighbour_case"]==["103/200","121/856","mass"],"model")
        check(F(public["demand"])==F(flow["flow"]["required"])==F(flow["flow"]["maxflow"]) and
              F(public["deficit"])==F(flow["flow"]["deficit"])==0,"primary max flow")
        t,p,case=law["neighbour_case"];lo,hi=map(F,law["mass_band"])
        box=tuple(tuple(map(F,interval)) for interval in record["box"])
        _,cells=builder(lo,hi,F(t),F(p),case,False)(box,law["N"])
        atoms=[];rowtables=[]
        for a in law["atoms"]:
            d,w,mass=map(F,(a["d"],a["W"],a["mass"]))
            co=tuple(map(F,a["controls"]));cell=tuple(map(F,a["cell"]))
            check(co==(1,d,w,d*d,d*w,w*w,d*w*w) and cell[0]<=d<=cell[1] and cell[2]<=w<=cell[3],"cell controls")
            options=[(tag,tuple(tuple(map(F,rr)) for rr in rows[:-6])) for tag,rows,_,r in cells if cell==r]
            check(len(options)>=1 and len({rows for tag,rows in options})==1,"ambiguous cell label")
            tag,rows=options[0]
            check(len(rows)==law["rows"],"row count")
            atoms.append(dict(d=d,w=w,m=mass,co=co,cell=cell,branch=tag));rowtables.append(rows)
        slacks=[sum(a["m"]*sum(c*h for c,h in zip(a["co"],r[k],strict=True)) for a,r in zip(atoms,rowtables,strict=True))
                for k in range(law["rows"])]
        check(min(slacks)==F(law["min_slack"]) and min(slacks)>=0,"row evaluations")
        output.append(dict(source=record,law=public,atoms=atoms,tables=rowtables,slacks=slacks))
    return output

def witness(atoms):
    from math import lcm
    D=lcm(*(q.denominator for a in atoms for q in (a["d"],a["m"])))
    m=[int(a["m"]*D) for a in atoms];dem=[int(a["d"]*D)*p for a,p in zip(atoms,m)]
    W=[a["w"] for a in atoms];n=len(atoms);ss=2*n;tt=ss+1
    C=[[0]*(tt+1) for _ in range(tt+1)]
    for i in range(n):
        C[ss][i]=C[i+n][tt]=dem[i]
        for j in range(n):
            if W[i]+W[j]<=1:C[i][n+j]=m[i]*m[j]
    original=[r.copy() for r in C]
    flow=0
    while True:
        parents={ss:None};Q=deque([ss])
        while Q and tt not in parents:
            i=Q.popleft()
            for j,c in enumerate(C[i]):
                if c>0 and j not in parents:parents[j]=i;Q.append(j)
        if tt not in parents:break
        path=[];j=tt
        while j!=ss:i=parents[j];path.append((i,j));j=i
        t=min(C[i][j] for i,j in path)
        for i,j in path:C[i][j]-=t;C[j][i]+=t
        flow+=t
    check(flow==sum(dem),"unsatisfied demands")
    out=[[original[i][n+j]-C[i][n+j] for j in range(n)] for i in range(n)]
    cuts=[]
    for mask in range(1<<n):
        S=[i for i in range(n) if mask>>(i)&1]
        cuts.append(F(sum(min(dem[j],sum(original[i][n+j] for i in S)) for j in range(n))-sum(dem[i] for i in S),D*D))
    check(min(cuts)==0,"positive deficit")
    return D,out,cuts

def num(x):
    x=F(x)
    return str(x.numerator) if x.denominator==1 and x>=0 else f"({x})"

def vec(xs):
    return "["+",".join(xs)+"]"

def interval(vals):
    return "⟨"+",".join(num(x) for x in vals)+"⟩"

def bit(x):
    return "true" if x else "false"

def generated(data,index):
    from math import lcm
    g=SimpleNamespace()
    pure(GEN,{"Box","alpha_cap","psi_exact","box_params"},g.__dict__)
    g.__dict__.update(F=F,I_BCL=F(2,47),R_BCL=F(3197,10000))
    record=data["source"];law=data["law"];atoms=data["atoms"];t=F(489,20000)
    params,_=g.box_params(t,g.alpha_cap(t),record["box"])
    grid=sorted({F(0),F(1),F(1,6),F(1,3),F(1,2),F(2,3),F(5,6),*(w for t,e in [(F(1,2),F(1,100)),(F(51,100),F(1,100)),(F(52,100),F(1,100)),(F(54,100),F(1,100)),(F(57,100),F(2,100)),(F(61,100),F(1,25)),(F(2,3),F(1,30))] for w in (t,t+e,1-t,1-t-e))})
    dmax=params["dmax"].hi;q=params["q"]
    sites=[]
    for a in atoms:
        tag=a["branch"];low,side=tag[:2];u,k=tag[-2:];flags=list(tag[2:-2]); da,db,wl,wh=a["cell"]
        cand=[m for m in range(6) if (dmax*m/6,min(dmax*(m+1)/6,q.hi))==(da,db)] if low else [
              m for m in range(6) if (max(dmax*m/6,q.lo),dmax*(m+1)/6)==(da,db)]
        check(len(cand)==1 and len(flags)==9,"cell index")
        sites.append("⟨"+",".join([num(a["d"]),num(a["w"]),num(a["m"]),interval((da,db)),interval((wl,wh)),bit(low),bit(side),
            vec(map(bit,flags)),str(cand[0]),interval(grid[u:u+2]),bit(k)])+"⟩")
    D,flows,slacks=witness(atoms)
    check(slacks==list(map(F,law["cut_slacks_in_binary_subset_order"])),"exact annex cuts")
    namespace=f"Leaf{index}"
    body=['import Main_WitnessSiteReader',f'namespace SparseHalfSuite.OneSite.{namespace}',
          'def data : Law :=', '  { domain := ⟨'+','.join(interval(p) for p in law["box"]+[law["mass_band"]])+'⟩',
          '    sites := ['+',\n      '.join(sites)+']',f'    nrows := {law["rows"]}',
          '    minimumSlack := '+num(law['minimum_row_slack']), '    reportedDemand := '+num(law["demand"]),
          '    denominator := '+str(D),'    shipment := ['+',\n      '.join(vec(map(str,r)) for r in flows)+'] }',
          'def tableControls : List (List ℚ) := ['+',\n      '.join(vec(map(num,a["co"])) for a in atoms)+']',
          'def tableSlacks : List ℚ := '+vec(map(num,data["slacks"])),
          f'#print axioms SparseHalfSuite.OneSite.{namespace}.data',f'end SparseHalfSuite.OneSite.{namespace}']
    return '\n'.join(body)+'\n'

def leaf_source(i):
    prefix=f"SparseHalfSuite.OneSite.Leaf{i}"
    sizes=[(7,7,56),(6,6,56),(9,8,57)]
    n,p,r=sizes[i]
    return f'''import Main_WitnessSiteData{i}
import Main_WitnessSiteNetwork
namespace {prefix}
open BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def accepts : Bool :=
  lawOK data && data.sites.length=={n} && positions data=={p} && data.nrows=={r} &&
    (data.sites.map monomials)==tableControls && (totals data)==tableSlacks &&
    rowOK data && flowOK data && physicalOK data && cutsOK data && decide (Saturates data)
theorem verified : accepts = true := by decide +kernel

theorem feasible : data.sites.length={n} ∧ positions data={p} ∧ data.nrows={r} ∧
    lawOK data=true ∧ flowOK data=true ∧ physicalOK data=true ∧ (totals data).length={r} ∧
    (∀ z∈totals data, 0≤z) ∧ (∀ mask<2^data.sites.length, 0≤cutSlack (demands data) (capacities data) mask) ∧
    Saturates data ∧ (∀ S : Finset (Fin data.sites.length), ∑ i∈S, siteDemand data i ≤
      ∑ j, min (siteDemand data j) (∑ i∈S, siteCapacity data i j)) := by
  have success := verified
  simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at success
  rcases success with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨law,hS⟩,hP⟩,hR⟩,_⟩,_⟩,rowsOk⟩,flow⟩,physical⟩,cuts⟩,sat⟩
  have rowsProof := all_row_slacks rowsOk
  exact ⟨hS,hP,hR,law,flow,physical,rowsProof.1.trans hR,rowsProof.2,all_transport_cuts cuts,sat,hall sat⟩
#print axioms {prefix}.verified
#print axioms {prefix}.feasible
end {prefix}
'''

def write_instances():
    for index,data in enumerate(reconstruct()):
        source=generated(data,index)
        path=ROOT/'lean_suite'/f'Main_WitnessSiteData{index}.lean'
        if not path.is_file() or path.read_text('utf-8')!=source:path.write_text(source,'utf-8',newline='\n')
        leaf=ROOT/'lean_suite'/f'Main_WitnessSiteLeaf{index}.lean'
        proof=leaf_source(index)
        if not leaf.is_file() or leaf.read_text('utf-8')!=proof:leaf.write_text(proof,'utf-8',newline='\n')

if __name__=="__main__" and "--generate" in __import__("sys").argv:
    write_instances()
elif __name__=="__main__":
    for data in reconstruct():
        print(len(data['atoms']),len(data['slacks']),len(set(a["cell"] for a in data["atoms"])))
