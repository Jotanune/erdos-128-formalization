from common import *
import hashlib,re,contextlib,io
f=D/"cert_hybrid_24773_1000000.json";buf=io.StringIO();s=time.monotonic()
try:
    with contextlib.redirect_stdout(buf):
        erik.ast_audit_self()
        erik.verify_n8(str(f))
except AssertionError as ex:
    match=re.fullmatch(r"FAILED! max_L = ([-0-9/]+)",str(ex));assert match
    maximum=F(match[1]);assert maximum>0
else:raise AssertionError("Unexpected baseline success")
out=buf.getvalue();n,total=map(int,re.search(r"Strictly negative graphs: (\d+)/(\d+)",out).groups());worst=int(re.search(r"worst graph h=(\d+)",out)[1])
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write("ablation_fixed_weights.json",dict(beta="24773/1000000",display=float(maximum),maximum=str(maximum),negative=n,total=total,worst=worst,seconds=time.monotonic()-s,certificate_sha256=sha(f),unchanged_verifier_sha256=sha(Path(erik.__file__)),new_theta_rows_ignored=2))
(D/"ablation_fixed_weights.out").write_text(out,encoding="utf-8")
print(n,total,worst,maximum)
