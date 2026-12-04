from audit_fraction import *
import ast,types
import numpy as np
sys.path.insert(0,str(D.parent))
import library as arm
def main():
    src=ast.parse((M/"fractional.py").read_text(encoding="utf-8-sig"))
    chosen=[node for node in src.body if isinstance(node,ast.FunctionDef) and node.name in ("vector","primitives")]
    env={"np":np,"math":math,"arm":arm};exec(compile(ast.Module(chosen,type_ignores=[]),"original_fractional.py","exec"),env)
    data,r=first();z=json.loads((D/"fractional_410.json").read_bytes());coef=coeff_bal(F(data["b"]),F(r["ell"]),r["a"],r["k"],F(data["l"])/2,F(data["u"])/2)
    num,den=env["vector"](arm.tables()[r["t"],r["h"]],coef+[F(0)],r["v"],r["den"])
    expected=list(map(F,z["matrix_fractions"]));assert expected==[F(int(x),den) for x in num]
    print("410/410, residual = 0")
    doc=dict(compared=410,max_abs_difference="0",columns_sha256=hashlib.sha256((D/"fractional_410.json").read_bytes()).hexdigest(),producer_sha256=hashlib.sha256((M/"fractional.py").read_bytes()).hexdigest(),primitive_table_sha256=hashlib.sha256((D.parent/"twoarm_counts.pkl.gz").read_bytes()).hexdigest())
    (D/"fractional_comparison.json").write_text(json.dumps(doc,indent=2),encoding="utf-8")
if __name__=="__main__":main()


