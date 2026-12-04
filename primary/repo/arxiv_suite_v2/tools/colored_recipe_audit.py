"""Decode nonzero linear multipliers with the exact frozen row constructors."""
from collections import Counter
import ast
from fractions import Fraction as F
from hashlib import sha256
import importlib.util
import inspect
import json
from colored_geometry_audit import BOX as ARCH, OUT as SUITE, read_archive

GEN=SUITE.parent/".aporithm/research/COMPLETADO_02445_20261121/generador_02445.py"

def hashed(path):return sha256(path.read_bytes()).hexdigest()
def read(path):return json.loads(path.read_bytes())
def decode(ab):return tuple(tuple(map(F,x)) for x in ab)

def definitions(path,names,env):
    tree=ast.parse(path.read_text(encoding="utf-8-sig"),filename=str(path))
    tree.body=[node for node in tree.body if isinstance(node,(ast.ClassDef,ast.FunctionDef)) and node.name in names]
    assert {node.name for node in tree.body}==set(names)
    exec(compile(tree,str(path),"exec"),env)

def sparse_terms(expr):
    return {k:str(v) for k,v in sorted(expr.coef.items()) if v}

def verify():
    receipt=read(ARCH/"round3_partial_receipt.json")
    coverage=read(ARCH/"round3_verified_coverage.json")["proofs"]
    files=("round3_dual.py","round3_xy_sdp.py","round3_box_products.py",
           "round3_integer_base.pkl.gz","round3_integer_features.pkl.gz","round3_local_products.pkl.gz")
    hashes={name:hashed(ARCH/name) for name in files}
    assert all(receipt["critical"][k]==v for k,v in hashes.items())
    gen_hash=hashed(GEN)
    assert gen_hash=="4afd15dd93fdd7caa4dbecb75709af337579f42f2377611c9b5df872344e49b5"
    spec=importlib.util.spec_from_file_location("frozen_recipe_geometry",GEN)
    g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
    env=dict(F=F,inspect=inspect,g=g,T=F(489,20000),I=F(2,47),A=F(919,2500),c=F(163,500))
    definitions(ARCH/"round3_xy_sdp.py",["clip","local","system"],env)
    definitions(ARCH/"round3_box_products.py",["geo_rows"],env)
    definitions(ARCH/"round3_dual.py",["Expr","exact_anchor","recipes"],env)
    def rows(name):
        return read_archive(ARCH/name)
    base=rows("round3_integer_base.pkl.gz")
    base.update(rows("round3_local_products.pkl.gz"));aux=rows("round3_integer_features.pkl.gz")
    boxes=read(ARCH/"pending_123.json")
    output={};family=Counter();total=0
    for key,proof in sorted(coverage.items()):
        source=ARCH/proof["path"]
        assert source.parent==ARCH and source.name.startswith("round3_cert_") and hashed(source)==proof["sha256"]
        cert=read(source);case=cert["case"]
        region=decode(proof["box"] if proof["box"] is not None else cert.get("box_override") or boxes[int(case)][0])
        recipes=env["recipes"](base,aux,region,cert["branch"],cert["phase"]!="pilot",cert["phase"] in ("cuts","localized"))
        den=int(cert["mult_den"]);assert den>0
        sides=[];weights=[]
        for side,items in enumerate(cert["linear"]):
            table={};nrows=0
            for group,j,wt in items:
                assert isinstance(wt,int) and wt>=0 and 0<=group<len(recipes[side])
                if not wt:continue
                label,affine=recipes[side][group]
                terms=sparse_terms(affine)
                assert terms and j>=0
                for name in terms:
                    if name=="1":assert j==0
                    elif name.startswith("main") or name.startswith("aux"):
                        marked=name.startswith("aux")
                        vec=aux[marked][name[3 if marked else 4:]][0]
                        assert j==0 and len(vec)==(5927 if marked else 1031)
                    else:assert j<base[name][0]._shape[0]
                gid=str(group)
                if gid not in table:table[gid]=dict(name=label,terms=terms,weights=[])
                table[gid]["weights"].append([j,str(F(wt,den))])
                family[label]+=1;nrows+=1
            sides.append(table);weights.append(nrows);total+=nrows
        output[key]=dict(certificate=source.name,sha256=proof["sha256"],region=[[str(x) for x in ab] for ab in region],
            phase=cert["phase"],regime=cert["branch"],sides=sides,nonzero=weights)
    assert len(output)==17
    return dict(sources=hashes,geometry_sha256=gen_hash,proofs=output,nonzero_multipliers=total,
                used_row_names=dict(sorted(family.items())))
if __name__=="__main__":
    result=verify()
    outfile=SUITE/"build/colored-linear-recipes.json"
    outfile.write_text(json.dumps(result,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8")
    print(len(result["proofs"]),result["nonzero_multipliers"],len(result["used_row_names"]),hashed(outfile))
