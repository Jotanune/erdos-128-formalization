"""Batch four independent certificates per Lean module (<60 s per module)."""
from pathlib import Path
import re
from colored_ledger_tables import BASE,emit as ledgers
from colored_collection_tables import emit as collections

def combine(parts):
    header=[];body=[];checks=[];ns="SparseHalfSuite.ColoredCuts.IntegerLedger"
    scope=None
    for s in parts:
        for line in s.splitlines():
            if line.startswith("import "):
                if not re.fullmatch(r"import Main_ColoredLedgerCase(?:0[5-9]|1[0-6])",line) and line not in header:header.append(line)
            elif line.startswith("namespace "):
                scope=line.rsplit(".",1)[-1];body.append(line)
            elif "by native_decide" in line:
                decl=re.fullmatch(r"theorem (\w+) : (\w+)=true := by native_decide",line)
                assert decl and scope,repr(line)
                checks.append((scope+"."+decl.group(1),scope+"."+decl.group(2)+"=true"))
            elif not line.startswith("#print "):body.append(line)
    name="batch"+checks[0][0].split(".")[0][-2:]
    body+=[f"namespace {ns}",f"theorem {name} : "+" ∧ ".join(a for _,a in checks)+" := by native_decide"]
    for ix,(q,statement) in enumerate(checks):
        projection=".2"*ix+(".1" if ix+1<len(checks) else "")
        body.append(f"theorem {q} : {statement} := {name}{projection}")
    body+=[f"end {ns}",f"#print axioms {ns}.{name}"]+[f"#print axioms {ns}.{q}" for q,_ in checks]
    return "\n".join(header+body)+"\n"

def sources():
    l=ledgers();c=collections()
    selected={k:v for k,v in l.items() if not re.search(r"Case(?:0[5-9]|1[0-6])$",k)}
    selected.update({k:v for k,v in c.items() if k.endswith("00") or k.endswith("Data")})
    first=[c[f"Main_ColoredCollectionCase{i:02}"] for i in range(1,5)]
    selected["Main_ColoredCollectionFirst"]=combine(first)
    for begin in (5,9,13):
        parts=[]
        for i in range(begin,begin+4):
            parts.extend([l[f"Main_ColoredLedgerCase{i:02}"],c[f"Main_ColoredCollectionCase{i:02}"]])
        selected[f"Main_ColoredDualBatch{begin:02}"]=combine(parts)
    return selected,l|c

if __name__=="__main__":
    selected,all_individual=sources()
    for k,s in all_individual.items():
        p=BASE/"lean_suite"/(k+".lean")
        if k not in selected and p.exists():
            assert not p.with_suffix(".olean").exists() and p.read_bytes()==s.encode(),p
            p.unlink()
    for k,s in selected.items():
        p=BASE/"lean_suite"/(k+".lean")
        if not p.exists() or p.read_bytes()!=s.encode():p.write_bytes(s.encode())
        print(p.name,len(s))
