"""Supply six-root physical prices to both discovery and the independent verifier."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
P=Path(__file__).parent
def add(file,old,new):
    p=P/file;s=p.read_text("utf8")
    if new in s:return
    assert s.count(old)==1,(file,old)
    p.write_text(s.replace(old,new),"utf8")
add("active_transfer.py",'                if key.startswith(("HQ4_","S4P_")):', '''                if key.startswith("FRC6_"):
                    import six_quota
                    _,raw,d=six_quota.row(key,b,l,h,I)
                elif key.startswith(("HQ4_","S4P_")):''')
add("floor_union.py",'        if key.startswith(("HQ4_","S4P_")):', '''        if key.startswith("FRC6_"):
            from six_quota import audited
            return audited(key,b,l,h,I)
        if key.startswith(("HQ4_","S4P_")):''')
add("compact_search.py","        import quartet_rows","""        import six_quota
        for key in six_quota.keys():
            k,v,d=six_quota.row(key,b,l,h,I);base[(k,)]=(v[:,None],(F(1),),d)
        import quartet_rows""")
add("compact_search.py","        def new(p,it):","""        def new(p,it):
            if it in (0,2,5):yield from six_quota.improve(p,b,l,h,I)""")

