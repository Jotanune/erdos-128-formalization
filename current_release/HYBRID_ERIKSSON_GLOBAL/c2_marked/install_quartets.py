"""Connect the two verified separation families to discovery and to exact replay."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
P=Path(__file__).parent
def add(file,old,new):
    p=P/file;s=p.read_text("utf8")
    if new in s:return
    assert s.count(old)==1,(file,old)
    p.write_text(s.replace(old,new),"utf8")
add("active_transfer.py",'                if key.startswith("LIFT4_"):','''                if key.startswith(("HQ4_","S4P_")):
                    import quartet_rows
                    _,raw,d=quartet_rows.row(key,b,l,h,I)
                elif key.startswith("LIFT4_"):''')
add("floor_union.py",'        if key.startswith("OB4_"):','''        if key.startswith(("HQ4_","S4P_")):
            from quartet_rows import audited
            return audited(key,b,l,h,I)
        if key.startswith("OB4_"):''')
add("compact_search.py","        if additional is not None:",'''        import quartet_rows
        for k,v,d in quartet_rows.initial(b,l,h,I):base[(k,)]=(v[:,None],(F(1),),d)
        if additional is not None:''')
add("compact_search.py","        def new(p,it):","""        def new(p,it):
            for k in quartet_rows.hq.propose_float(p,l,h):yield quartet_rows.row(k,b,l,h,I)""")
add("verify_floor.py","and F(0)<I<=F(1,25) and 8*b","and F(0)<I<=F(2,47) and 8*b")

