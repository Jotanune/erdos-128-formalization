from pathlib import Path
import os,json,math
from fractions import Fraction as F
for n in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[n]="1"
P=Path(__file__).resolve().parent
def main():
    g=list(map(F,json.loads((P/"gram_weighted_prices.json").read_bytes())))
    n=list(map(F,json.loads((P/"remainder_receipt.json").read_bytes())["other_columns"]))
    f=list(map(F,json.loads((P.parent/"ratchet/c3w243_receipt.json").read_bytes())["ceilings"]))
    assert all(x+y==z for x,y,z in zip(g,n,f,strict=True))
    d=math.lcm(*(x.denominator for x in g+n+f))
    data="#["+",\n".join(f"({int(x*d)},{int(y*d)})" for x,y in zip(g,n))+"]"
    template=(P/"LedgerPartsFragment.txt").read_text(encoding="utf-8")
    (P/"LedgerParts243.lean").write_text(template.replace("LEDGERDATA",data).replace("COMMON_DEN",str(d)),encoding="utf-8")
if __name__=="__main__":main()

