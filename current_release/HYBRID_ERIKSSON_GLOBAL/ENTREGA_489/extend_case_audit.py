"""Preserve the proof dependencies of newly available quartic and six-root rows in later releases."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
p=Path(__file__).with_name("world_case_release.py");s=p.read_text("utf8")
if 'from branch_markers import quote as marked_price' not in s:
    s=s.replace('from scalar_branch import name as branch_label','from scalar_branch import name as branch_label\nfrom branch_markers import quote as marked_price')
    s=s.replace('conditional={k for k in labels if k.startswith("B4S_")}','conditional={k for k in labels if k.startswith(("B4S_","BR4_"))}')
    s=s.replace('assert conditional<={branch_label(mask,pivot,side,j) for j in range(7)}','''for k in conditional:
                    if k.startswith("BR4_"):
                        marked_price(k,s,l,h,I,mask,pivot,side,True)
                        deps.update([P/"branch_markers.py",P/"branch_pipeline.py",P/"four_cut_product.py",P/"quartet_rows.py"])
                    else:assert k in {branch_label(mask,pivot,side,j) for j in range(7)}''')
    s=s.replace('                if lab.startswith("LIFT4_"):','''                if lab.startswith("HQ4_"):
                    deps.update([P/"density_quartic.py",P/"DensityQuartic.lean",P/"DENSITY_QUARTIC.md",C/"quartic_physical.json"])
                if lab.startswith("S4P_") or lab.startswith("BR4_") and "_budget" in lab:
                    external=H/"margin/closure489"
                    deps.update([P/"quartet_rows.py",external/"s4p_rows.py",external/"s4p_verify.py",external/"S4PQuartets.lean",external/"s4p_acceptance.json"])
                if lab.startswith("FRC6_"):
                    external=H/"margin/closure489"
                    deps.update([P/"six_quota.py",external/"frc6_rows.py",external/"frc6_prove.py",external/"frc6_binary_minima.json",external/"frc6_portfolio.json"])
                    for other in ("SixQuota.lean","FRC6Physical.lean","frc6_acceptance.json"):
                        if (external/other).exists():deps.add(external/other)
                if lab.startswith("LIFT4_"):''')
    s=s.replace('            for fp in w.band_evidence(s,l,h,I):','''            if I>F(1,25):deps.add(H/"c2_physical/next/cheap_improve/density_band/ADMISSIBLE_CUT_RANGE.md")
            for fp in w.band_evidence(s,l,h,I):''')
    p.write_text(s,"utf8")

