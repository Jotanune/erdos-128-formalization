"""Identify the stronger strict minimum-degree claim and replay its archived quadratic identities."""
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import re
from zipfile import ZipFile
from census import OUT
from catalogue_selected_support import SHELF

CASES=(
 ("d=2, eleven sites","weighted_r2_grotzsch_all_degree_third_r5.md","weighted_r2_branch_cone_checker_r5_result.json"),
 ("d=2, twelve sites","weighted_r2_vega12_all_degree_third_r7.md","weighted_r2_vega12_all_degree_third_checker_r7_result.json"),
 ("d=2, thirteen sites","vega13_degree_third_r7.md","vega13_threshold_checker_r7_result.json"),
 ("d>=4","weighted_r2_vega_aggregate_r10_uniform_d4.md","weighted_r2_vega_aggregate_r10_uniform_d4_result.json"),
 ("d=3, mu=0","digests/counterexample-r10-mu0-complement.md","counterexample-r10-mu0-checker.json"),
 ("d=3, mu=1","digests/vega-mu1-d3-r11.md","weighted_r2_vega_d3_full_r11_audit_result.json"),
)

def number(s):
    if s.startswith("(/ "):
        a,b=s.removeprefix("(/ ").removesuffix(")").split()
        return Fraction(a)/Fraction(b)
    return Fraction(s)

def tracker():
    shelf=SHELF/"01_INVENTARIO"
    with (shelf/"manifiesto.csv").open("r",encoding="utf-8-sig",newline="") as stream:
        index={r["path"]:r for r in csv.DictReader(stream)}
    by_hash={r["sha256"]:r for r in index.values()}
    def pin(r):
        return {k:r[k] for k in ("path","pack","sha256","bytes")}
    def data(r):
        with ZipFile(shelf/"copias"/r["pack"]) as archive:
            b=archive.read(r["path"])
        assert len(b)==int(r["bytes"]) and sha256(b).hexdigest()==r["sha256"]
        return b
    main=index["digests/minimum-degree-one-third-r11.md"]
    text=data(main).decode("utf-8-sig")
    assert "todas las filas de grado de esa variante≥1/3" in text
    records=[]
    for i,(case,proof,receipt) in enumerate(CASES):
        p,r=index[proof],index[receipt]
        prose=data(p).decode("utf-8-sig")
        audit=json.loads(data(r))
        v=dict(case=case,proof=pin(p),receipt=pin(r),historical_scope=audit["scope"])
        if i<3:
            assert not audit["missing_patterns"]
            rows=[]
            for original in audit["audits"]:
                assert original["status"]=="accepted"
                ir=by_hash[original["input_sha256"]];orr=by_hash[original["result_sha256"]]
                table,witness=json.loads(data(ir)),json.loads(data(orr))
                n=11+i
                degree=list(combinations_with_replacement(range(n),2))
                monomials=[tuple(pair) for pair in table["monomials"]]
                assert len(monomials)==len(degree) and set(monomials)==set(degree)
                denominators,target=table["row_denominators"],table["target"]
                assert all(isinstance(z,int) and z>0 for z in denominators)
                assert [Fraction(x,d) for x,d in zip(target,denominators)]==[Fraction(1+(u!=v),50) for u,v in monomials]
                cols=table["branches"]+table["generators"]
                coeff=[number(q) for q in witness["weights"]]
                assert witness["status"]=="sat" and len(coeff)==len(cols)
                assert min(coeff)>=0 and sum(coeff[:len(table["branches"])])==1
                assert all(len(col["coefficients"])==len(degree) for col in cols)
                paid=[Fraction(0)]*len(degree)
                for weight,col in zip(coeff,cols):
                    if weight:
                        for h,value in enumerate(col["coefficients"]):
                            if value:
                                paid[h]+=weight*value
                assert paid==target
                rows.append(dict(sector=original["tag"],active=sum(x>0 for x in coeff),
                             coefficients=len(target),input=pin(ir),witness=pin(orr)))
            v.update(quadratic_identities=rows,scalar_coefficients=sum(x["coefficients"] for x in rows))
        else:
            assert "1/3" in prose or "tercio" in prose
            v["historical_verdict"]=audit.get("status",audit.get("result"))
        records.append(v)
    assert [len(r["quadratic_identities"]) for r in records[:3]]==[3,16,10]
    assert sum(r["scalar_coefficients"] for r in records[:3])==2356
    extra=index["counterexample-r11-shared-residual-audit.json"]
    assert json.loads(data(extra))["status"]=="all_common_residual_checks_valid"
    return dict(catalogue_keys=["F07","F08","F09"],primary=pin(main),
        graph_theorem="Every finite triangle-free graph with minimum degree strictly greater than n/3 has a floor(n/2)-vertex set with at most n^2/50 edges.",
        weighted_hypothesis="Every row of the FIXED Vega variant, including zero-capacity sites, has degree at least 1/3. Rows deleted by the definition of the variant are absent.",
        sources=records,additional_independent_review=pin(extra),checked_scalar_coefficients=2356,
        checked_sector_count=29,external=["Brandt–Thomassé classification","Bedenknecht–Mota–Reiher–Schacht, Theorem 1.2","Razborov Corollary 3.7 on the large-independence branch for d=2"],
        status="Historical complete case decomposition, with an independent numerical check of the signed polynomial coefficient equations of the 29 finite sectors here. Full physical correspondence has not been reaudited in the present suite.",
        first_unverified_step="At d=2 match each nonzero energy column on its exact closed sign cell to a single feasible half of the same original Vega graph, including transported and clamped profiles for the two twelve-site variants; then verify the active sign cells exhaust all admissible weights up to the stated automorphisms. For d>=3 attach the analytic purchase domains to the signed identities of their separate receipts.")

if __name__=="__main__":
    d=tracker()
    (OUT/"build/catalogue-degree-third.json").write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n","utf-8",newline="\n")
    print(d["checked_sector_count"],d["checked_scalar_coefficients"])
