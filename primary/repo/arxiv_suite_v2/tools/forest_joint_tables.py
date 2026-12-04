"""Bind the executable degree/energy tests to the event's actual box and archived rows."""
from fractions import Fraction as F
from hashlib import sha256
import json
from forest_joint_panels import BASE,joint_events
from forest_neighbour_tables import rational_lit

FOLDER=BASE/"build/forest-joint-pilot"
def rat(x):
    return rational_lit(F(x))

def const(values):
    return "⟨"+",".join(map(rat,values))+"⟩"

def rule(a):
    if a=="vacant":return ".vacant"
    if isinstance(a,list):
        assert a[0]=="mixed" and len(a)==4
        return ".mixed "+" ".join(map(rat,a[1:]))
    assert a in ("one","capacity","lowerHalf","tail","flip","upperHalf")
    return ".endpoint ."+a

def grid(items):
    return "[\n  "+",\n  ".join("⟨"+rat(end)+",."+piece+","+rule(lo)+","+rule(hi)+"⟩" for end,piece,lo,hi in items)+"]"

def module(row):
    e=row["event"];name=f"Main_ForestJointLeaf{e:06d}"
    ns=f"SparseHalfSuite.JointLeaf{e:06d}"
    panel=row["energy"];a=const(row["coefficients"][0]);b=const(row["coefficients"][1])
    setup=["import Main_ForestArchivedDegreeTerminal","open SparseHalfSuite.Cuts",
           "open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape",
           "namespace "+ns,"def region : OuterRecord:="+const(v for pair in row["region"] for v in pair),
           "def bills : PanelParameters:=⟨"+const(panel["base"])+","+",".join(map(rat,panel["other"]))+"⟩",
           "def left : Multipliers:="+a,"def right : Multipliers:="+b,
           "def smallPrice : List Slab:="+grid(row["grids"][0]),"def bias : List Slab:="+grid(row["grids"][1])]
    # The corresponding finite arithmetic proof is large: two full degree grids and the energy partition.
    setup+=["theorem checked : archivedTerminal .ordinary region bills left right "+str(row["fixed"]).lower()+
            " smallPrice bias "+str(panel["n"])+"=true:=by native_decide",
            "theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=",
            "  archived_terminal_sound .ordinary region bills left right "+str(row["fixed"]).lower()+
            " smallPrice bias "+str(panel["n"])+" checked lo hi","end "+ns,
            "#print axioms "+ns+".checked","#print axioms "+ns+".terminal",""]
    return name,ns+".terminal","\n".join(setup)

def records():
    for path in sorted(FOLDER.glob("*.json")):
        row=json.loads(path.read_bytes());assert path.stem==str(row["event"])
        yield row,module(row)

def generate():
    for row,(name,decl,code) in records():
        dest=BASE/"lean_suite"/(name+".lean")
        if not dest.exists() or dest.read_bytes()!=code.encode():dest.write_bytes(code.encode())

def validate(modules):
    from forest_direct_subdivision import residual
    unlinked={i for i,tag,_ in residual() if tag=="momentos_conjuntos"}
    entries={r["event"]:(r,m) for r,m in records() if m[0] in modules}
    found=set();panels=0;energies=0;names=[]
    for e,box,event in joint_events():
        if e not in entries:continue
        row,(name,decl,code)=entries[e]
        assert decl in modules[name]["declarations"] and modules[name]["source"]==sha256(code.encode()).hexdigest()
        assert tuple(tuple(map(F,ab)) for ab in row["region"])==box
        assert row["archive_event_hash"]==sha256(json.dumps(event,sort_keys=True).encode()).hexdigest()
        assert row["coefficients"]==event["coefficients"] and row["fixed"]==event.get("upper_price",False)
        assert [F(row["energy"]["base"][i]) for i in (5,14)]==list(map(F,event["ceilings"]))
        found.add(e);names.append(name)
        panels+=sum(len(s) for s in row["grids"]);energies+=row["energy"]["n"]
    assert found==set(entries)
    return dict(leaves=len(found&unlinked),boxes=len(found),replayed=len(found),already_covered=len(found-unlinked),
                degree_intervals=panels,energy_intervals=energies,modules=names)
if __name__=="__main__":generate()
