"""Replay the eight rational residual endpoints against the archived box with its exact coordinates."""
import json
import subprocess
import sys
from pathlib import Path
from fractions import Fraction
from hashlib import sha256

SUITE=Path(__file__).resolve().parents[1]
PRIMARY=SUITE.parent/"nexus_bound/cycles/b02"
def replay():
    script=PRIMARY/"adversary_replay.py"
    source=PRIMARY/"box_certificate.json"
    assert sha256(script.read_bytes()).hexdigest()=="1e10b2b370a8aed454dad66a65533ffeab57a0bc4e2a83d49952b7fb1f721e7b"
    assert sha256(source.read_bytes()).hexdigest()=="42c37281d2b9a65ec1975f1c63731fe6a505a606db0185cf16f6c994aaf6f252"
    result=subprocess.run([sys.executable,"-B",str(script),source.name],cwd=SUITE,check=True,timeout=60,capture_output=True)
    data=json.loads(result.stdout)
    assert data["sha256"]==sha256(source.read_bytes()).hexdigest() and data["endpoint_count"]==8 and data["solver_calls"]==0
    assert all(Fraction(row["negative_debt_upper"])<0 for row in data["endpoints"])
    data.pop("wall_s_internal")
    return data

if __name__=="__main__":
    data=replay()
    for lang in ("en","es"):
        (SUITE/"main_paper"/lang/"anc/incidence-box.json").write_bytes((PRIMARY/"box_certificate.json").read_bytes())
    (SUITE/"build/incidence-box.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print(data["endpoint_count"],data["alpha"],data["Jtop_upper"])
