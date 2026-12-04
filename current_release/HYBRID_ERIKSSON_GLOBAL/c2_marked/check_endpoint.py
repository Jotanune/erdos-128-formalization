from setup import *
from decimal import Decimal,localcontext
m=H/"margin";r=read(m/"ENDPOINT_FREEZE.json")
for k,v in r["hashes"].items():assert sha(m/k)==v
b=F(r["threshold"]);assert b==F(49,2000)-F(1,2**40)>F(489,20000)
assert r["strict"] and r["previous_exponent"]>r["new_exponent"]==40
base=read(H.parent/"arxiv_suite_v2"/"build"/"forest-universal-instance.json")
assert base["covered_upper"]==98886 and base["covered_lower"]==189
lg=(m/"endpoint_lean.log").read_text(encoding="utf-8-sig")
assert "error:" not in lg and "sorryAx" not in lg and "Lean.ofReduceBool" in lg
f=(m/"BandEndpoint.lean").read_text(encoding="utf-8-sig")
for text in ["Historical.lower_root lo hi","Entire.full","Entire.allBooks","arbitrary_threshold","mixed_forest_closed_simplex"]:assert text in f
with localcontext() as ctx:
    ctx.prec=60;display=str(Decimal(b.numerator)/Decimal(b.denominator))
save("universal_checkpoint.json",dict(strict=True,threshold=b,decimal=display,freeze_sha=sha(m/"ENDPOINT_FREEZE.json"),larger_than_target=b-F(489,20000),dependencies=["R4Rounding.LargeCut (2/47)","DensityCut below 2486/10000 at 1/25","DensityCut above 3197/10000 at 1/25"],axiom_note="Lean.ofReduceBool inherited from archived numerical decision, no new mathematical axioms",checked_trees=[189,98886],archived_forest_target=base["threshold"]))
print(display)

