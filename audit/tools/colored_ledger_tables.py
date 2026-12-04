"""Emit reproducible Lean instances for the exact two-sided contraction."""
import hashlib
import json
from pathlib import Path

BASE=Path(__file__).resolve().parents[1]
DATA=BASE/"build/colored-exact-contraction"
NS="SparseHalfSuite.ColoredCuts.IntegerLedger"
PREFIX="Main_ColoredLedger"


def text(name):
    return (DATA/name).read_text(encoding="ascii").strip()


def quoted(name):
    return json.dumps(text(name),ensure_ascii=True)


def emit():
    m=json.loads(text("manifest.json"))
    out={}
    out[PREFIX+"Columns"] = (
        "import Main_ColoredIntegerLedger\nnamespace "+NS+"\n"
        +"def plainSource : String := "+quoted("columns0.txt")+"\n"
        +"def markedSource : String := "+quoted("columns1.txt")+"\n"
        +"def ownerSource : String := "+quoted("owner.txt")+"\n"
        +"def plainColumns := parseCols plainSource\n"
        +"def markedColumns := parseCols markedSource\n"
        +"theorem column_dimensions : (plainColumns.map Array.size,markedColumns.map Array.size)=(some 1031,some 5927) := by native_decide\n"
        +"end "+NS+"\n#print axioms "+NS+".column_dimensions\n"
    )
    for ix,(case,c) in enumerate(sorted(m["cases"].items())):
        module=PREFIX+f"Case{ix:02}"
        line=[f"import {PREFIX}Columns",f"import {PREFIX}Owner",f"namespace {NS}.Archive{ix:02}"]
        for side in range(2):
            stamp=f"{ix:02}{side}"
            line+=[f"def w{side} : String := "+quoted(f"weights{stamp}.txt"),f"def cap{side} : String := "+quoted(f"caps{stamp}.txt"),
                   f"def d{side} : Int := "+str(c["sides"][side]["common_denominator"])]
        line+=[f"def ceiling : Int := {c['negative_integer_ceiling']}",f"def scale : Int := {m['scale']}",
              "def check : Bool := program plainColumns w0 cap0 d0 scale && program markedColumns w1 cap1 d1 scale && ownerProgram ownerSource cap0 cap1 ceiling",
              "theorem exact_charges : check=true := by native_decide",f"end {NS}.Archive{ix:02}",
              f"#print axioms {NS}.Archive{ix:02}.exact_charges"]
        out[module]="\n".join(line)+"\n"
    return out


if __name__=="__main__":
    for key,value in emit().items():
        if "Case" in key and int(key[-2:])>4:continue
        path=BASE/"lean_suite"/(key+".lean")
        payload=value.encode("ascii" if value.isascii() else "utf-8")
        if not path.exists() or path.read_bytes()!=payload:
            path.write_bytes(payload)
        print(key,len(payload),hashlib.sha256(payload).hexdigest())
