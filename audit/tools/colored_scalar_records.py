"""Bind every signed scalar price to its exact nonzero row in the 17 frozen duals."""
from fractions import Fraction as F
from hashlib import sha256
import json
from colored_recipe_audit import SUITE as BASE
from forest_joint_tables import const,rat

def receipt():
    raw=(BASE/"build/colored-linear-recipes.json").read_bytes()
    source=json.loads(raw)
    prices=[]
    for label,record in sorted(source["proofs"].items()):
        # Only the independently reconstructed nonzero expressions are consumed.
        rows={r["name"]:{k:F(v) for k,v in r["terms"].items()} for r in record["sides"][0].values()}
        box=[list(map(F,ab)) for ab in record["region"]]
        box[0][1]=min(box[0][1],F(4339,10000));box[2][0]=max(box[2][0],F(411,10000))
        def exact(name, terms):
            assert rows[name]=={k:v for k,v in terms.items() if v},(label,name,rows[name],terms)
        def pair(prefix,key,pattern="P_H4",names=("lo","hi")):
            ans=[]
            for direction,suffix in zip((1,-1),names):
                name=prefix+suffix
                offset=rows[name].get(pattern,0)
                exact(name,{pattern:offset,key:direction})
                ans.append(-direction*offset)
            return ans
        assert pair("x_","P_x_H5","P_H5")==box[0]
        vals=[v for prefix,key in (("i","P_i_H4"),("j","P_j_H4"),("C","P_eXY_H4"),("P","P_P_H4"))
              for v in pair(prefix,key)]
        l,u=box[3]
        exact("Ll",{"P_eXY_H4":1,"P_2xy_H4":-l/2})
        exact("Lh",{"P_eXY_H4":-1,"P_2xy_H4":u/2})
        exact("B09",{"P_i_H4":1,"P_P_H4":F(3,20),"P_H4":-F(61291,940000)})
        T=F(489,20000)
        for name,z,d in (("z_lo",box[1][0],1),("z_hi",box[1][1],-1)):
            exact(name,{"P_j_H4":d,"P_x2_H4":d*z/4,"P_2xy_H4":-d*z/8,
                        "P_y2_H4":-d*(1-z)*4*T,"P_H4":-d*z*(F(2,47)-T)})
        # The signed row coefficients at every active flag matter; the primary
        # row arrays and rational weights are pinned in the parent receipt.
        names={"x_lo","x_hi","ilo","ihi","jlo","jhi","Clo","Chi","Plo","Phi","Ll","Lh","B09","z_lo","z_hi"}
        active=sum(len(g["weights"]) for g in record["sides"][0].values() if g["name"] in names)
        prices.append(dict(certificate=label,certificate_sha256=record["sha256"],box=[[str(v) for v in ab] for ab in box],
                           prices=[str(n) for n in vals],active=active))
    assert len(prices)==17
    return dict(parent_sha256=sha256(raw).hexdigest(),row_names=15,active=sum(r["active"] for r in prices),records=prices)

def lean(data):
    body=["import Main_ColoredScalarRecord","open SparseHalfSuite.Cuts","namespace SparseHalfSuite.ColoredCuts",
          "def archiveScalarPrices : List CutPrices:=["]
    body.append(",\n".join("  ⟨"+const(v for ab in row["box"] for v in ab)+","+ ",".join(map(rat,row["prices"]))+"⟩"
                              for row in data["records"])+"]")
    body+=["theorem archived_scalar_prices : archiveScalarPrices.length=17 ∧ archiveScalarPrices.all CutPrices.check=true:=by decide +kernel",
           "end SparseHalfSuite.ColoredCuts","#print axioms SparseHalfSuite.ColoredCuts.archived_scalar_prices",""]
    return "\n".join(body)
if __name__=="__main__":
    d=receipt()
    (BASE/"build/colored-scalar-records.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    (BASE/"lean_suite/Main_ColoredArchivedPrices.lean").write_bytes(lean(d).encode())
    print(len(d["records"]),d["row_names"],d["active"])
