"""Replay the archived Higman–Sims finite certificate without its external launchers."""
import ast
from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from itertools import combinations, permutations
import json
from pathlib import Path
import re

SUITE = Path(__file__).resolve().parents[1]
PRIMARY = SUITE.parent/".aporithm/research/SELECTORES_GLOBALES_FIRMAS_150_20261121"
PIN = "871580577482d71c283f18e3b8de045f792d0a50be184451d268bce7bbb43d74"
PURE = {"build_higman_sims_and_auts", "exact_Bm_for_A_frac", "canonical_quotient_key",
        "verify_phase_CD_higman_sims_falsification"}
OUTPUT = SUITE/"build/signature-selectors.json"

def replay():
    raw = (PRIMARY/"certificado.py").read_bytes()
    assert sha256(raw).hexdigest() == PIN
    selected = [f for f in ast.parse(raw).body if isinstance(f,ast.FunctionDef) and f.name in PURE]
    assert {f.name for f in selected} == PURE
    environment = dict(F=Fraction, combinations=combinations, permutations=permutations)
    module = ast.Module(body=selected,type_ignores=[])
    exec(compile(module,"<archived-finite-certificate>","exec"), environment)
    output=StringIO()
    with redirect_stdout(output):
        environment["verify_phase_CD_higman_sims_falsification"]()
    raw_values = re.findall(r"B_([1-4])=(\d+/\d+)",output.getvalue())
    values = {int(i):Fraction(value) for i,value in raw_values}
    assert sorted(values)==[1,2,3,4] and values[1]>values[2]>values[3]>values[4]>Fraction(1,50)
    assert "11 claves" in output.getvalue()
    return dict(graph="Higman-Sims", weights="uniform", references=list(values),
                minima=[str(values[i]) for i in sorted(values)], quotient_keys=11,
                source_sha256=PIN, audited_functions=sorted(PURE),
                archived_audit_sha256=sha256((PRIMARY/"AUDITORIA.md").read_bytes()).hexdigest())

if __name__=="__main__":
    result=replay()
    OUTPUT.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(result)
