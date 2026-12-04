"""Emit the single 17-case theorem and record source/branch correspondence."""
from colored_exact_contraction import BASE,OUT,read,sha
from colored_ledger_tables import NS

def source():
    m=read(OUT/"manifest.json");n=m["atlas"]["0"]["coordinates"];k=m["atlas"]["1"]["coordinates"]
    lines=["import Main_ColoredCollectionCase00","import Main_ColoredCollectionFirst",
           "import Main_ColoredDualBatch05","import Main_ColoredDualBatch09","import Main_ColoredDualBatch13",
           "import Main_ColoredJointReader",f"namespace {NS}"]
    for ix in range(17):
        lines+=[f"namespace Archive{ix:02}",
                "def packet : Packet := ⟨plainColumns,markedColumns,lowerTables,ownerSource,cap0,cap1,w0,w1,",
                f"    linear0,linear1,gramInput,projectionInput,scale,ceiling,d0,d1,u0,u1,{n},{k}⟩",
                f"end Archive{ix:02}",
                f"theorem Archive{ix:02}.negative : Archive{ix:02}.packet.negative := Packet.sound _ ⟨Archive{ix:02}.exact_charges,Archive{ix:02}.raw_weights⟩"]
    lines+=["def archivedPacket : Fin 17→Packet := !["+ ",".join(f"Archive{i:02}.packet" for i in range(17))+"]",
            "theorem all_negative (i:Fin 17) : (archivedPacket i).negative := by",
            "  fin_cases i"]
    for i in range(17):lines.append(f"  · exact Archive{i:02}.negative")
    lines+=[f"end {NS}",f"#print axioms {NS}.all_negative"]+[f"#print axioms {NS}.Archive{i:02}.negative" for i in range(17)]
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    path=BASE/"lean_suite/Main_ColoredJointRegister.lean"
    data=source().encode()
    if not path.exists() or path.read_bytes()!=data:path.write_bytes(data)
    print(path.name,sha(path))
