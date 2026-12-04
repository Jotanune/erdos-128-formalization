"""Transcribe original integral multiplier, Gram and projection inputs to Lean."""
from fractions import Fraction
import hashlib
import json
from math import lcm
from colored_exact_contraction import BASE,OUT,BOX,read,sha,read_archive
from colored_ledger_tables import NS,PREFIX

def csv(values):return ",".join(map(str,values))
def pairlist(pairs):return csv(x for pair in pairs for x in pair)
def string(name,value):return "def "+name+" : String := "+json.dumps(value)
def packet(blocks):return "|".join("@".join(p) for p in blocks)

def emit():
    m=read(OUT/"manifest.json");atlas=[m["atlas"][str(i)]["names"] for i in range(2)]
    recipes=read(BASE/"build/colored-linear-recipes.json")
    tables=[]
    out={};shared=["import Main_ColoredCollectionReader",f"namespace {NS}"]
    for phase in ("alt","cuts"):
        source=BOX/f"round3_integer_{phase}.pkl.gz";assert sha(source)==m["source_sha256"][source.name]
        for tab in read_archive(source):
            i=len(tables);owners=list(map(int,tab["owner"]));rows=list(tab["rows"].values())
            cols=[[] for _ in owners];den=[]
            for j,(row,d) in enumerate(rows):
                den.append(int(d));assert len(row)==len(owners)
                for k,v in enumerate(row):
                    if v:cols[k].append((j,int(v)))
            shared += [string(f"lowerOwner{i}",csv(owners)),string(f"lowerColumns{i}","|".join(pairlist(v) for v in cols)),
                       string(f"lowerDen{i}",csv(den))]
            tables.append((owners,den))
    shared += ["def lowerTables := #["+ ",".join(f"readLower lowerOwner{i} lowerColumns{i} lowerDen{i}" for i in range(len(tables)))+"]",
               "theorem extension_dimensions : lowerTables.map (fun x=>x.map (fun t=>(t.owners.size,t.cols.size,t.rowDiv.size))) = #[some (1250,1250,13),some (222,222,23),some (1250,1250,13),some (222,222,77)] := by native_decide",
               f"end {NS}",f"#print axioms {NS}.extension_dimensions"]
    out["Main_ColoredCollectionData"]="\n".join(shared)+"\n"
    for ix,(case,record) in enumerate(sorted(recipes["proofs"].items())):
        hash1=m["cases"][case]["archive"];path=BOX/record["certificate"];assert sha(path)==hash1==record["sha256"]
        cert=read(path);detail=OUT/f"structure{ix:02}.json";assert sha(detail)==m["cases"][case]["factors_projections_sha256"]
        dec=read(detail);mult=int(cert["mult_den"]);sf=int(cert["factor_den"])
        denoms=[[],[]];linear=[[],[]];grams=[];proj=[]
        for side,groups in enumerate(record["sides"]):
            rawWeights={(str(g),j):wt for g,j,wt in cert["linear"][side] if wt}
            for gid,row in groups.items():
                flags=[]
                for j,q in row["weights"]:
                    v=rawWeights.pop((gid,j));assert Fraction(v,mult)==Fraction(q) and v>0
                    flags.append((j,v))
                recipe=[]
                for name,r in row["terms"].items():
                    off,n,d=atlas[side][name];q=Fraction(r);assert max(j for j,_ in flags)<n
                    recipe.append(csv((off,d,q.numerator,q.denominator)))
                    denoms[side].append(mult*d*q.denominator)
                linear[side].append([str(mult),pairlist(flags),";".join(recipe)])
            assert not rawWeights
        for g,(factor,primary) in enumerate(zip(dec["factors"],cert["ldl"],strict=True)):
            off,length,d=atlas[0]["gram"+str(g)];n=factor["width"];lower=factor["triangle"]
            assert n*(n+1)//2==length==len(lower) and lower==[v for group in primary for v in group] and factor["scale"]==sf
            grams.append([csv((off,n,d,sf)),csv(lower)])
            denoms[0].append(d*sf*sf)
        for t,projection in enumerate(dec["projections"]):
            slot=t+(2 if cert["phase"]=="cuts" else 0);off,n,d=atlas[0][projection["name"]]
            weights=cert["extra"][t];c=projection["common"];prices=projection["weights"];owners,div=tables[slot]
            assert len(prices)==len(weights)==len(div) and all(v*c==p*mult*rd for p,v,rd in zip(prices,weights,div))
            assert len(owners)==len(projection["charges"]) and len(projection["upper"])==n
            denoms[0].append(d*c)
            proj.append([csv((slot,off,d,c,mult)),csv(projection["upper"]),csv(weights),csv(prices)])
        ns=f"{NS}.Archive{ix:02}"
        line=[f"import {PREFIX}Case{ix:02}","import Main_ColoredCollectionData",f"namespace {ns}"]
        for side in range(2):
            D=m["cases"][case]["sides"][side]["common_denominator"]
            u=lcm(D,*denoms[side])
            line += [string(f"linear{side}",packet(linear[side])),f"def u{side} : Int := {u}"]
        line += [string("gramInput",packet(grams)),string("projectionInput",packet(proj)),
                 f"def checkedRaw : Bool := collectionProgram lowerTables linear0 gramInput projectionInput w0 d0 u0 {m['atlas']['0']['coordinates']} &&",
                 f'    collectionProgram lowerTables linear1 "" "" w1 d1 u1 {m["atlas"]["1"]["coordinates"]}',
                 "theorem raw_weights : checkedRaw=true := by native_decide",f"end {ns}",f"#print axioms {ns}.raw_weights"]
        out[f"Main_ColoredCollectionCase{ix:02}"]="\n".join(line)+"\n"
    return out

if __name__=="__main__":
    for key,value in emit().items():
        if "Case" in key and key[-2:]!="00":continue
        path=BASE/"lean_suite"/(key+".lean");payload=value.encode("utf-8")
        if not path.exists() or path.read_bytes()!=payload:path.write_bytes(payload)
        print(key,len(payload),hashlib.sha256(payload).hexdigest())
