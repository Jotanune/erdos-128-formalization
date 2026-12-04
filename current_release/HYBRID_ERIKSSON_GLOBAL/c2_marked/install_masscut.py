"""Connect the validated rooted products to discovery and to independent host-price replay."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
import json
P=Path(__file__).resolve().parent
def edit(path,old,new):
    txt=path.read_text("utf8");assert txt.count(old)==1,(path,old);path.write_text(txt.replace(old,new),"utf8")

gate=json.loads((P.parent/"c4_master/mass_cut_gate.json").read_bytes());assert gate["verified_prices"]==14760 and len(gate["physical"])==6
edit(P/"compact_search.py","        import six_quota\n",'''        import mass_cut
        for key in read(ROOT/"mass_cut_gate.json")["keys"]:
            v,d=mass_cut.row(key,b,h,I);base[(key,)]=(v[:,None],(F(1),),d)
        import six_quota
''')
edit(P/"active_transfer.py",'                if key.startswith("FRC6_"):', '''                if key.startswith("MCT_"):
                    import mass_cut
                    raw,d=mass_cut.row(key,b,h,I)
                elif key.startswith("FRC6_"):''')
edit(P/"floor_union.py",'        if key.startswith("FRC6_"):', '''        if key.startswith("MCT_"):
            from mass_cut import row
            v,d=row(key,b,h,I,True);return v*F(1,d)
        if key.startswith("FRC6_"):''')
edit(P.parent/"ENTREGA_489/world_case_release.py",'                if lab.startswith("FRC6_"):', '''                if lab.startswith("MCT_"):
                    deps.update([P/"mass_cut.py",P/"mass_cut_gate.py",C/"mass_cut_gate.json",P/"InteriorMassCut.lean",P/"InteriorMassCut.log",P/"MASS_CUT.md"])
                if lab.startswith("FRC6_"):''')
edit(P.parent/"ENTREGA_489/world_case_release.py",'''                    for other in ("SixQuota.lean","FRC6Physical.lean","frc6_acceptance.json"):
                        if (external/other).exists():deps.add(external/other)''','''                    manifest=external/"frc6_verified.json"
                    assert sha(manifest)=="d918c426699da4afbd6a343b73ee6386fbf64310fcd565fd6f15d8cf63dbd189"
                    deps.update([manifest,external/"frc6_controls.json",external/"FractionalSixLift.lean",external/"FractionalSixLift.log",external/"FractionalSix.lean",external/"FRC6.md",external/"frc6_BCL_comparison.json"])''')
