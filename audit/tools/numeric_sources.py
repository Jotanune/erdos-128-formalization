import re
from collections import defaultdict
from pathlib import Path
from census import OUT,V1,SP,BOX,ROOT,read,safe,sha
from assemble import DOCS
def norm(t):
    t=re.sub(r"\\(?:d|t)?frac\s*\{(\d+)\}\s*\{(\d+)\}",r"\1/\2",t)
    t=t.replace("{,}",".").replace(r"\,","").replace("\u202f","").replace("−","-").replace("{.}",".")
    return t
def fracs(t):
    return set(re.findall(r"(?<![\d./])\d+/\d+(?![\d/]|[A-Za-z])",norm(t)))
def integers(t):
    plain=norm(t)
    s=re.sub(r"(?<![\d/,.])([1-9]\d{0,2})([.,]\d{3})+(?![\d.,/])",lambda m:re.sub("[.,]","",m[0]),plain)
    return set(re.findall(r"\d+",s))|set(re.findall(r"\d+",plain))
def corpus(doc,provenance):
    base={Path(p) for r in provenance["claims"] if r["doc"]==doc for p in r["sources"]}
    families=provenance["families"]
    for group,paths in families.items():
        applies=(doc=="main" and group.startswith(("Control","Origen","Diagnóstico","Auditoría","Entradas","Cortes regionales","Intercambio colectivo","Incidencia del grado"))) or (doc=="rigidity" and group.startswith(("Ventanas","Radios","Tres colores","Cocientes finitos"))) or (doc=="inertia" and group.startswith(("Subcúbicos","Composición")))
        if applies:base.update(map(Path,paths))
    if doc=="main":
        from historical_atom_receipt import build as historical_derivations
        attached=historical_derivations()
        assert attached==read(OUT/"build/historical-atom-and-cheap-cut.json")
        base.add(OUT/"build/historical-atom-and-cheap-cut.json")
        base.update(OUT/"lean_suite"/(m+".lean") for m in attached["modules"])
        base.update(V1/l/f"erdos128_{l}.tex" for l in ("en","es"))
        upper=OUT/"build/forest-upper-baseline.json"
        upper_data=read(upper)
        from forest_upper_baseline import generate as upper_source
        from hashlib import sha256
        actual, expected=upper_source()
        rec=read(OUT/"lean_suite/receipts/Main_ForestArchiveUpperBaseline.json")
        assert expected==upper_data and rec["source"]==sha256(actual.encode()).hexdigest()
        assert "UpperBaseline.physical'" in rec["output"]
        base.add(upper)
        density_receipt=OUT/"build/catalogue-density-certificate.json"
        density=read(density_receipt)
        assert [x["coefficients"] for x in density["rational_receipts"]]==[12,66,66,66,12,12,12,12]
        from density_purchases_receipt import build as physical_purchases
        purchases=physical_purchases(density["rational_receipts"],density["archived_interpolation_checker"])
        assert purchases==read(OUT/density["formal_receipt"]) and purchases["endpoints"]==density["formal_endpoints"]
        base.update([density_receipt,Path(density["raw_source"]["path"]),OUT/density["formal_receipt"],
                     OUT/"lean_suite/Main_DensityWindowComplete.lean"])
        for block, file in (("b23", "audit_b23.md"), ("b24", "joint_two_component_cut.md")):
            base.add(ROOT / "nexus_bound/cycles" / block / file)
        base.update(SP/k for k in ("r4_repair_cert.json","r4_iter_cert.json","r4_hub_cert.json","r3_round_receipt.json") if (SP/k).is_file())
    for pp in list(base):
        if pp.name=="checkpoint4_manifest.json":continue
        if pp.suffix.lower()==".md":
            s=safe(pp).read_text(encoding="utf-8-sig")
            for name in re.findall(r"\]\(([^)#]+\.(?:md|json|lean))\)",s,re.I):
                if ":" in name or name.startswith("/") or doc=="main" and pp.parent==BOX:continue
                q=(pp.parent/name).resolve()
                if BOX in q.parents or ROOT/"nexus_region4" in q.parents:continue
                if q.is_file() and q.stat().st_size<1200000:base.add(q)
    return sorted(base)
def coverage(doc,provenance):
    fs=defaultdict(list);nums=defaultdict(list)
    for p in corpus(doc,provenance):
        raw=safe(p).read_text(encoding="utf-8-sig",errors="replace")
        for f in fracs(raw):fs[f].append(str(p))
        for n in integers(raw):nums[n].append(str(p))
    from fractions import Fraction as F
    equivalent={"main":{},"cayley":{"2/100":"1/50","4/16":"1/4"},"rigidity":{"2/16":"1/8"},"inertia":{}}
    for notation,canonical in equivalent[doc].items():
        assert F(notation)==F(canonical) and canonical in fs
        fs[notation].extend(fs[canonical])
    if doc=='main':
        identity=F(1,32)*F(13,20)**2
        assert identity==F(169,12800)<F(1,50)
        scalar=OUT/"lean_suite/Main_HistoricalAtomScalar.lean"
        assert "dense_envelope" in scalar.read_text("utf8")
        fs[str(identity)].append(str(scalar)+"#dense_envelope")
        from fractions import Fraction as F
        decoys=SP/"r4_decoys.json"
        signed=SP/"r4_six.json"
        law=OUT/"lean_suite/Main_PolicyDecoyFamily.lean"
        row_key=lambda g:(tuple(g["units"]),tuple(map(tuple,g["edges"])))
        certified={row_key(v["row"]) for v in read(signed)}
        assert len(certified)==6
        prices=set()
        for v in read(decoys)["rows"]:
            if v.get("tag")!="disjoint" or row_key(v["row"]) not in certified:continue
            u=v["row"]["units"]
            assert len(u)==13 and [11,12] in v["row"]["edges"]
            eps=F(sum(u[11:]),sum(u))
            assert eps in [F(1,500),F(1,200),F(1,100)]
            normalized=tuple(F(o[0])/(1-eps)**2 for o in v["outputs"])
            prices.add((eps,normalized))
        a,b=((F(25381,1240020),F(42143,2066700)),(F(2599,143641),F(5749,287282)))
        assert prices=={(e,t) for e in (F(1,500),F(1,200),F(1,100)) for t in (a,b)}
        assert {str(p) for t in (a,b) for p in t}<=fracs(law.read_text(encoding="utf-8"))
        for t in (a,b):
            for price in t:
                for destination,key in ((fs,str(price)),(nums,str(price.numerator)),(nums,str(price.denominator))):
                    destination[key].extend(map(str,(decoys,signed,law)))
        six_types=OUT/"build/colored-per-type.json"
        contractions=OUT/"build/colored-exact-contraction/manifest.json"
        hist=read(six_types)["proofs"]; contracted=read(contractions)["cases"]
        assert hist.keys()==contracted.keys() and len(hist)==17
        for key,row in hist.items():
            assert row["refinements"]==contracted[key]["sides"][1]["size"]
            assert row["certificate_sha256"]==contracted[key]["archive"]
        nums[str(sum(row["refinements"] for row in hist.values()))].extend(map(str,(six_types,contractions)))
        third_file=OUT/"build/catalogue-degree-third.json"
        third=read(third_file)
        assert sum(r["scalar_coefficients"] for r in third["sources"][:3])==third["checked_scalar_coefficients"]==2356
        nums[str(third["checked_scalar_coefficients"])].append(str(third_file))
        degree_receipt=OUT/"build/catalogue-vega-degree.json"
        degree=read(degree_receipt)
        assert degree["total_pairs"]==sum(r["polar_pairs_checked"] for r in degree["records"])==2338
        for lang in ("en","es"):
            anc=OUT/"main_paper"/lang/"anc"
            assert sha(anc/"vega-degree.json")==degree["public_data_sha256"]
            assert sha(anc/"check-degree-profiles.py")==degree["public_checker_sha256"]
        for q in degree["bounds"]:
            fs[q].append(str(degree_receipt))
        nums[str(degree["total_pairs"])].append(str(degree_receipt))
        from catalogue_literature import RECEIPT, publications
        for key,record in publications().items():
            for value in record["fractions"]:
                fs[value].append(f"{RECEIPT}#{key}")
            nums[record["date"][:4]].append(f"{RECEIPT}#{key}")
        for fraction in read(OUT/"build/signature-selectors.json")["minima"]:
            fs[fraction].append(str(OUT/"build/signature-selectors.json"))
        topology=OUT/"build/forest-archive-shape.json"
        root_sizes=read(topology)["root_leaves"]
        assert sum(root_sizes)==99075
        for n in root_sizes:nums[str(n)].append(str(topology))
        row_register=OUT/"build/colored-physical-register.json"
        physical=read(row_register)
        assert physical["active"]==sum(physical["counts"].values())==76196
        for n in (physical["active"],sum(map(len,physical["families"].values()))):nums[str(n)].append(str(row_register))
        manifest=OUT/'lean_suite_manifest.json'
        receipt=OUT/"build/colored-geometric-orbits.json"
        product_rows=read(receipt)
        assert product_rows["exact_integer_entries"]==product_rows["types"]*product_rows["pair_products"]*product_rows["anchor_classes"]
        nums[str(product_rows["exact_integer_entries"])].append(str(receipt))
        features=OUT/"build/colored-feature-orbits.json"
        feature_rows=read(features)
        assert feature_rows["entries"]==[len(feature_rows["unmarked_features"])*feature_rows["types"],
                                        len(feature_rows["marked_features"])*feature_rows["marked_types"]]
        for n in [*feature_rows["entries"],feature_rows["unquotiented_marks"]]:nums[str(n)].append(str(features))
        squares=OUT/"build/colored-square-orbits.json"
        sq=read(squares)
        assert sq["cells"]==sum(g["integer_entries"] for g in sq["orders"].values())
        for n in [sq["cells"],sq["nonzero"],sq["psd_blocks"]]:nums[str(n)].append(str(squares))
        groups=read(manifest)['nominal_forest_leaf_checks']
        prior={k:r for k,r in groups.items() if k not in {"supplemental","direct_panels","split_direct_panels","archived_joint_single","archived_joint_batches","correlated_moments","direct_correlated","clipped_historical","clipped_joint","clipped_joint_hulls","shared_centered_hulls","last_centered_rows","direct_remaining_rows","compiled_joint_rows"}}
        assert len({tag for r in prior.values() for tag in r['original_leaf_tags']})==sum(len(r['original_leaf_tags']) for r in prior.values())
        extra=read(OUT/"build/forest-extra-pure.json")
        assert extra["previously_linked"]==sum(r["leaves"] for r in prior.values())
        assert extra["additional"]==groups["supplemental"]["leaves"]
        direct=groups["direct_panels"]
        files=sorted((OUT/"build/forest-direct-batches").glob("*.json"))
        batches=[read(p) for p in files]
        assert len(batches)==137 and sum(b["accepted"] for b in batches)==direct["leaves"]
        assert sum(len(b["groups"]) for b in batches)==direct["boxes"]
        assert sum(g["witness"]["n"] for b in batches for g in b["groups"])==direct["panels"]
        for n in (direct["leaves"],direct["boxes"],direct["panels"]): nums[str(n)].append(str(manifest))
        subdivision=groups["split_direct_panels"]
        for k in ("terminal_boxes","panels","leaves"):nums[str(subdivision[k])].append(str(manifest))
        for key,r in groups.items():
            if key in {"archived_joint_single","archived_joint_batches","correlated_moments"}:
                for metric in ("leaves","boxes","degree_intervals","energy_intervals"):
                    nums[str(r[metric])].append(str(manifest))
                continue
            if key in {"direct_panels","direct_correlated","clipped_historical","clipped_joint","clipped_joint_hulls","shared_centered_hulls","last_centered_rows","direct_remaining_rows","compiled_joint_rows"}:
                for label in ("leaves","boxes","panels","terminals"):
                    if label in r:nums[str(r[label])].append(str(manifest))
                continue
            assert r['leaves']==sum(r['original_leaf_tags'].values())
            for n in (r['boxes'],r['leaves'],*r['original_leaf_tags'].values()):nums[str(n)].append(str(manifest))
        scalar_file=OUT/"build/colored-scalar-records.json"
        scalar=read(scalar_file)
        assert scalar["active"]==sum(r["active"] for r in scalar["records"])
        nums[str(scalar["active"])].append(str(scalar_file))
        scan=read(OUT/"build/forest-joint-scan.json")
        assert scan["passed"]==len(set(scan["passed_events"])) and scan["inconclusive"]+scan["passed"]==scan["inspected"]
        for metric in ("passed","inspected","inconclusive"):
            nums[str(scan[metric])].append(str(OUT/"build/forest-joint-scan.json"))
        joint=read(OUT/"build/forest-joint-coverage.json")
        for metric in ("replayed","degree_intervals","energy_intervals","additional_distinct"):
            nums[str(joint[metric])].append(str(OUT/"build/forest-joint-coverage.json"))
        nums[str(sum(groups[k]["leaves"] for k in ("guard","pure","neighbour")))].append(str(manifest))
        nums[str(sum(r['leaves'] for r in prior.values()))].append(str(manifest))
        nums[str(sum(r['leaves'] for r in groups.values()))].append(str(manifest))
        nums[str(99075-sum(r['leaves'] for r in groups.values()))].append(str(manifest))
    return fs,nums
if __name__=="__main__":
    pr=read(OUT/"build/provenance.json")
    for doc,rel in DOCS.items():
        fs,ns=coverage(doc,pr)
        s=(OUT/rel/"en"/(doc+"_en.tex")).read_text(encoding="utf-8").split(r"\begin{document}",1)[1]
        print(doc,"fractions",sorted(fracs(s)-fs.keys()),"counts>=100",sorted(x for x in integers(s)-ns.keys() if int(x)>=100))

