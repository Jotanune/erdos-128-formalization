"""Audit the sealed bilingual release. Reads receipts and certificates, never runs research jobs."""
import os,sys
for variable in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[variable]="1"
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/"tools"))
import re,json,hashlib,tarfile,csv
from fractions import Fraction as F
from collections import Counter
from pypdf import PdfReader
from census import OUT,ROOT,SP,BOX,CP,V1,read,sha,safe,dump
from assemble import DOCS
from trace import ids,labels,readtxt
from numeric_sources import coverage,fracs,integers,norm
from package import sources
AUTHOR=r"Javier N\'u\~nez Gallego-Albertos"
BANNED=re.compile(r"(?i:\b(?:Agent(?:e)?\s*[123]|Checkpoint\s*[1-4]|CP[1-4]|NEXUS|APORITHM|VALID_WITH_SCOPE|MATHEMATICAL_GOAL_MET|R[1-4](?:[._]\d+)?|B(?:0[1-9]|[1-7]\d|8[0-3])|R15[01]|TE0[89]|C0[12457]|P(?:11|29)|T142|IP(?:07|26|36|43|45|50|5[2-5])|ASTRA|GLOBAL-FIRST|ckpt_root1|root[01]|legacy_sign_independent|monograf[ií]a\s+R05)\b)|\bBALANCE\b|[A-Za-z]:[\\/]")
def must(ok,msg):
    if not ok: raise ValueError(msg)
def numtext(raw):
    s=norm(raw)
    return re.sub(r"(?<![\d/,.])([1-9]\d{0,2})([.,]\d{3})+(?![\d.,/])",lambda m:re.sub("[.,]","",m[0]),s)
def need(raw,values,scope):
    for value in map(str,values):
        grouped=re.sub(r"(?<=\d)[.,](?=\d{3}(?:[^\d]|$))","",norm(raw))
        must(any(re.search(r"(?<!\d)"+re.escape(value)+r"(?!\d)",v) for v in (raw,norm(raw),numtext(raw),grouped)),scope+" missing "+value)
def figures_text(p):return PdfReader(p).pages[0].extract_text() or ""
def logcheck(p):
    t=readtxt(p);must("Output written on" in t and not re.search(r"^!|undefined references|Citation .+ undefined|Reference .+ undefined|There were undefined|multiply defined|Rerun to get",t,re.M|re.I),str(p))
    widths=[float(n) for n in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide",t)]
    must(max(widths,default=0)<=5,"Horizontal overflow "+str(p))
    return max(widths,default=0)
def structured():
    m=read(CP/"checkpoint4_manifest.json");h=read(CP/"cp4_historical_audit.json");rr=read(CP/"cp4_r2_1_receipt.json")
    r3=read(SP/"r3_delivery.json");r4=read(SP/"r4_delivery.json");a=read(BOX/"round3_verified_coverage.json");hard=read(BOX/"round3_hardest_profile.json")
    w=read(SP/"r3_window.json");p=read(SP/"r4_repair_cert.json");ds=r4["results"]
    must(h["totals"]==m["historical"]["totals"]==a["checkpoint4"]["totals"]=={"A":19870,"B":175,"C":0},"Historical categories")
    must(sha(CP/"cp4_historical_audit.json")==a["checkpoint4"]["historical_audit_sha256"],"Historical receipt SHA")
    must(sum(h["totals"].values())==20045 and h["legacy_sign_independent_all_leaves"]==0,"Historical total")
    roots=m["historical"]["roots"];must(sum(r["candidate_count"]+r["non_candidates"] for r in roots)==27304 and [r["candidate_count"] for r in roots]==[1293,18752],"Both historical roots")
    forest=m["forest49"];must(sum(forest["root_leaves"].values())==forest["total_leaves"]==99075 and sum(map(F,forest["root_volumes_exact"]))==F(forest["total_4d_volume_exact"])==F(19,58750),"Forest")
    replay=m["r2_1"];must(rr==replay and replay["closed"]==replay["certified"]+replay["geometric_cuts"]==16661 and replay["geometric_cuts"]==14 and replay["failures"] in ([],0),"Replay")
    hist=a["history"];start=hist["entrada"];end=hist["R3.6"];remaining=a["remaining"];surv=read(BOX/"round3_survivors.json")
    must((start["open_origins"],start["open_leaves"],end["open_origins"],end["open_leaves"])==(19,4075,16,3208) and start["open_leaves"]-end["open_leaves"]==867,"Frontier")
    must({str(k) for k in m["agent1"]["origins_R3"]}-remaining.keys()=={"70","74","75"} and len(remaining)==16 and sum(map(len,remaining.values()))==3208,"Original regions")
    must(remaining.keys()==surv["origins"].keys() and all(set(remaining[k])=={v["leaf"] for v in surv["origins"][k]} for k in remaining),"Survivor IDs")
    mm=hard["multiplicativity"];gap=F(mm["moments"]["x"]["pair"])-F(mm["moments"]["x"]["mean"])**2
    must(gap==F(mm["pair_minus_square"]["x"]) and gap>0 and hard["origin"]=="43" and len(remaining["43"])==797,"Pair consistency")
    must(len({x["name"] for x in w})==len(w)==r3["window"]["count"]==42 and max(F(x["value"]) for x in w)<F(3,125),"42 fixed controls")
    must(next(x["value"] for x in w if "175208" in x["name"])==r3["window"]["repaired"]=="8639/364500","Residual complement")
    weights=p["row"]["units"];x=p["x"];edges=p["row"]["edges"];s=sum(weights)
    must(sum(x)==s and all(0<=a<=2*b for a,b in zip(x,weights,strict=True)) and F(sum(x[i]*x[j] for i,j in edges),4*s*s)==F(p["free"])==F(ds["repaired"]["free"]),"Free quota")
    must(F(2*sum(weights[i]*weights[j] for i,j in edges),s*s)==F(ds["repaired"]["rho"]) and p["free"]=="1224/82369","Density")
    must(ds["hub"]["n"]==ds["iter"]["n"]==16 and ds["hub"]["maximal"] and ds["iter"]["maximal"] and all(F(v)>F(1,50) for row in (ds["hub"],ds["iter"],ds["disjoint"][0]) for v in row["values"]),"Hybrid obstructions")
    must(sum(ds["attacks"][k]["count"] for k in ("window500","windowAnneal","windowHubs"))==ds["window"]["count"]==4140 and ds["balanced"]["all"]["distinct"]==1703,"Search coverage")
    lean=read(OUT/"build/source-census.json")["lean"]
    blocks=Counter("base" if not k.startswith(("R3_","R4_")) else k[:2] for k,v in lean.items() if v["native"])
    must(blocks=={"base":9,"R3":5,"R4":5} and len(lean)==94,"Lean census")
    for k,v in lean.items():
        src=SP/"lean"/(k+".lean");rec=src.with_suffix(".receipt.json");r=read(rec)
        must(sha(src)==r["source"]==v["source"] and sha(rec)==v["receipt"] and sha(src.with_suffix(".olean"))==v["olean"]==r["olean"] and "4.21.0" in r["version"],k)
        stripped=re.sub(r"--[^\n]*","",re.sub(r"/-.*?-/","",readtxt(src),flags=re.S))
        must(not re.search(r"\b(?:sorry|admit)\b",stripped),"Unfinished Lean proof "+k)
    for k,hsh in r3["verified_hashes"].items():
        if k=="r3_window.json":must(sha(SP/k)==hsh,k)
    bcl=F(15,94);ccz=F(7,50);delta=F(919,2500);p0=F(3197,20000);alpha=F(439,500)
    cube=((1-alpha)*p0+alpha*F(1,40)/2+p0/10)/2
    rounded=((1-alpha)*p0+alpha*F(3,50)/2+p0/100)/2
    for density,T in [(F(256,1000),F(3,125)),(F(266,1000),F(489,20000))]:
        must((density/2-4*T)**2<8*T*(2*T-F(2,47)),"Density guard")
    return {"front":[49,F(49,2000),F(489,20000),bcl/2,ccz/2,"0.256","0.266",123,57,44,19,16,3208,cube,delta**2/2],
    "historical":[27304,20045,19870,175,16661,99075,forest["total_4d_volume_exact"],4075,867,1031,797,str(gap),7000000],
    "spectral":[r3["window"]["repaired"],ds["repaired"]["shore"],ds["repaired"]["free"],ds["repaired"]["old"],ds["repaired"]["L"],ds["repaired"]["rho"],"3/98","5/324","42/42",*ds["hub"]["values"],*ds["iter"]["values"],*ds["disjoint"][0]["values"],*ds["window"]["maxima"],4140,1703,m["agent2"]["delivery"]["distinct_graphs"],"62/70",cube,rounded,94,75,19,618],"scale":r3["window"]["original_minimum_interval"],"gap":str(gap)}
def signatures(path):
    raw=readtxt(path);s=labels(raw)
    return {"labels":s,"sections":re.findall(r"\\toc(?:sub)*section \{(?:[^{}]|\{[^{}]*\})*\}\{([\d.A-Z]+)\}",raw),"citations":re.findall(r"\\citation\{([^}]+)\}",raw),"bibliography":dict(re.findall(r"\\bibcite\{([^}]+)\}\{([^}]+)\}",raw))}
def verify():
    pr=read(OUT/"build/provenance.json");pkg=read(OUT/"build/package-checks.json");lock=read(OUT/"build/release-integrity.json")
    for p,h in pr["sources"].items():must(sha(safe(p))==h,"Primary source changed "+p)
    q=structured();result={}
    for doc,rel in DOCS.items():
        sides=[];fs,ns=coverage(doc,pr)
        for lang in ("en","es"):
            folder=OUT/rel/lang;job=doc+"_"+lang;tex=folder/(job+".tex");raw=readtxt(tex);pdf=folder/(job+".pdf")
            must(set(folder.rglob("*.tex"))=={tex},"Unexpected public TeX")
            must(not BANNED.search(raw),"Internal term "+str(BANNED.search(raw))+" "+job)
            must(re.findall(r"\\author\{(.*?)\}",raw)==[AUTHOR] and r"\documentclass[11pt]{amsart}" in raw and r"\pdfoutput=1" in raw,"Authorship "+job)
            declaration=("I independently reviewed and verified" if lang=="en" else "He revisado y verificado de forma independiente")
            must(len([l for l in raw.splitlines() if declaration in l])==1 and any(l.startswith("% "+declaration) for l in raw.splitlines()),"Personal statement "+job)
            must(r"% \address{}" in raw and r"% \email{}" in raw,"Contact placeholders")
            rawbody=raw.split(r"\begin{document}",1)[1];sig=signatures(tex.with_suffix(".aux"));sides.append(sig)
            must(sorted(ids(raw))==sorted(r["id"] for r in pr["claims"] if r["doc"]==doc),"Unmapped theorem "+job)
            if doc=="main":
                part=rawbody.split(r"\label{sec:trace-regions}",1)[1].split(r"\section",1)[0]
                b23=read(ROOT/"nexus_bound/cycles/b23/checks_auditor_b23.json")["arithmetic"]
                b24=read(ROOT/"nexus_bound/cycles/b24/audit_checks.json")["arithmetic"]
                target=F(489,20000)
                need(part,[b23["regional_bound"],b23["subguard_bound"],b23["L04_at_degree_cap"],
                           str(target-F(b24["target_margin"])),"919/2500","4339/10000","411/10000",
                           "151/1000","3197/20000","27/1000","3/1000","11/500","19/500","17/500",
                           "488999/20000000","48899/2000000","488899/20000000"],job+" regional bounds")
                clauses = (["of weight zero",r"\emph{every} minimum cut","for one minimum cut",
                            "every minimum cut fails","strictly greater than half","initial threshold fixed"]
                           if lang=="en" else ["soporte positivo",r"\emph{cada} corte mínimo","en algún corte mínimo",
                            "todo corte mínimo incumple","superar estrictamente la mitad","umbral inicial fijo"])
                for clause in clauses+[r"\Delta\le A_0",r"D_K(v)>1/10",r"D_X(v)\ge(x-\epsilon)/2",
                                      r"i+\tfrac3{20}",r"\frac{A_0}{4}(z+I+\delta)"]:
                    must(clause in part,job+" regional hypothesis "+clause)
                must(b23["L04_at_degree_cap"]==b24["L04_at_degree_cap"] and
                     F(b23["regional_bound"])+F(b23["margin"])==target and
                     F(b24["natural_block_max"]) <= target-F(b24["target_margin"]) and
                     F(b24["fixed_block_max"]) <= target-F(b24["target_margin"]),"Regional arithmetic")
                for name in ("front","historical","spectral"):need(rawbody,q[name],job+" "+name)
                need(rawbody,["20291/846000","2133/98000","4769/200000","27/6250","25381/1240020","806898503/40000000000","41/42","31/42","16384","410","1058","0.02384","0.02394"],job)
                for tag,values in {"t:transfer":["15/188","7/100"],"t:cutwindow":["0.256","0.266","3/125","489/20000"],"p:progress":[123,57,44,19,16,867,3208],"t:clip":["20291/846000","2133/98000"],"t:newresults":["464617/20000000","844561/12500000"],"p:bipcenter":["919/2500","844561/12500000"],"p:cubicarc":["1/40","1/50","464617/20000000"]}.items():
                    block=raw.split(r"\label{"+tag+"}",1)[1].split(r"\end{",1)[0]
                    need(block,values,job+" "+tag)
            else:
                required={"cayley":["15/752","1/18800","1/4700","1/64","1/80"],"rigidity":["2/5","1/54","1/72","5/288","23/1152","1151/57600","2/25","1/150","1/64"],"inertia":[6719,8747,4216,314908,672,638,341,5962,3120,240,"5306482688/2684354560","4/25"]}[doc]
                need(rawbody,required,job+" structural")
            if doc=="inertia":
                ev=ROOT/".aporithm/research/CONTINUO_GLOBAL_20261113"
                src=read(ev/"C07_GENERAL_VERIFICADOR_INDEPENDIENTE.json")["blocks"]
                tab=read(folder/"anc/contact-tables.json")
                must(all(tab[k]==src[v] for k,v in (("pendant","H6"),("two-step","H7a"),("missing-interface","H7b"))),"Contact tables")
                primary=read(ev/"C05_VERIFICADOR_INDEPENDIENTE.json")
                subset=read(folder/"anc/paired-shores.json");must(all(v==primary[k] for k,v in subset.items()) and len(subset["leaves"])==672,"Shore certificates")
                pins=read(ROOT/".aporithm/audits/T142_CADENA_INDEPENDIENTE_20261112/T_MODELO/CONTROL_EXACTO.json")["sha256"]
                k=next(k for k in pins if k.endswith("arbol_modelo_142.jsonl"))
                must(sha(folder/"anc/twelve-site-tree.jsonl")==pins[k]==sha(ROOT/k),"Twelve-site tree")
            # All literal rational pairs are compared against the primary dossier; the following are printed algebraic intermediates.
            derived={"main":{"42/42"},"cayley":{"2/100","4/16"},"rigidity":{"2/16"},"inertia":set()}[doc]
            must(not (fracs(rawbody)-fs.keys()-derived),"Untraced fractions "+str(fracs(rawbody)-fs.keys()-derived))
            # 4/16 is the prefix of 4/16^2; 2/16 is the prefix of a squared term in the Walsh identity.
            if doc=="cayley":must(F(4,16**2)==F(1,64) and F(2,100)==F(1,50),"Model energies")
            nums=integers(rawbody)
            rounded_tokens=set()
            if doc=="main":
                low,high=map(F,q["scale"]);must(F("0.0290205875")<=low<=high<F("0.0290205876"),"Scale decimal")
                must(round(F(q["gap"])*10**10)==149314,"Pair gap decimal");rounded_tokens={"0290205875","49314"}
            if doc=="inertia":
                # Displayed thousands separators in 4,129, 6,719, 8,747 and 314,908 generate these substrings as well.
                must(all(str(n) in ns for n in (4129,6719,8747,314908)),"Small host counts")
                rounded_tokens={"129","719","747","908"}
            missing={n for n in nums-ns.keys()-rounded_tokens if int(n)>=100}
            must(not missing,"Untraced counts "+str(missing))
            figs=sorted((folder/"figures").glob("*.pdf"))
            must(len(figs)==(4 if doc=="main" else 1) and len(re.findall(r"\\begin\{figure\}",raw))==len(figs),"Figures "+job)
            for f in figs:must(not BANNED.search(figures_text(f)),"Figure jargon "+str(f))
            log=logcheck(tex.with_suffix(".log"));must("Warning--" not in readtxt(tex.with_suffix(".blg")),"BibTeX "+job)
            pages=PdfReader(pdf).pages;must(all("??" not in (p.extract_text() or "") for p in pages),"Unresolved PDF reference "+job)
            for p in [pdf,tex,tex.with_suffix(".bbl"),*figs]:
                must(lock["files"][p.relative_to(OUT).as_posix()]==sha(p),"Release SHA "+str(p))
            result[job]={"pages":len(pages),"numbered_statements":len(ids(raw)),"figures":len(figs),"sha256":sha(pdf),"max_hbox_pt":log,"literal_fractions":len(fracs(rawbody)),"sections":sig["sections"]}
        must(sides[0]==sides[1],"Different bilingual numbering/citation order "+doc)
        spanish=read(OUT/"build/clean-spanish-pdfs.json")[doc]
        reproduced=OUT/spanish["extracted"]
        actual=OUT/rel/"es"
        es_job=doc+"_es"
        must(sha(reproduced/(es_job+".pdf"))==spanish["sha256"]==sha(actual/(es_job+".pdf")),"Spanish clean extraction "+doc)
        must(not list(reproduced.rglob("*.bib")) and spanish["source"]=={p.relative_to(actual).as_posix():sha(p) for p in sources(actual,es_job)}, "Spanish clean inputs "+doc)
        row=pkg[doc];arch=OUT/row["archive"];ext=OUT/row["extracted"];folder=OUT/rel/"en";job=doc+"_en"
        must(sha(arch)==row["sha256"]==lock["files"][row["archive"]],"Archive SHA")
        must(not list(ext.rglob("*.bib")),"Clean rebuild used bibliography database")
        with tarfile.open(arch) as tf:
            names={p.relative_to(folder).as_posix() for p in sources(folder,job)}
            must(len(tf.getmembers())==len(names) and set(tf.getnames())==names,"Package inventory")
            for m in tf:
                must(m.isfile() and m.name in names,"Unexpected tar entry")
                digest=hashlib.sha256(tf.extractfile(m).read()).hexdigest()
                must(digest==row["members"][m.name]==sha(folder/m.name)==sha(ext/m.name),"Package member "+m.name)
        ep=ext/(job+".pdf");must(row["reproduces_distributed_bytes"] and sha(ep)==row["binary"]==sha(folder/(job+".pdf")),"Clean rebuild must reproduce distributed PDF bytes");logcheck(ext/(job+".log"))
        must(signatures(ext/(job+".aux"))==sides[0],"Clean numbering "+doc)
        original=PdfReader(folder/(job+".pdf")); rebuilt=PdfReader(ep)
        must(len(original.pages)==len(rebuilt.pages) and all(a.extract_text()==b.extract_text() for a,b in zip(original.pages,rebuilt.pages)),"Clean PDF content "+doc)
    return result
if __name__=="__main__":
    result=verify()
    from catalogue_coverage import reconciliation
    must(reconciliation()==read(OUT/"build/catalogue-reconciliation.json"),"Stale historical catalogue reconciliation")
    from pdf_coverage import locate
    must(locate()==read(OUT/"build/pdf-coverage.json"),"Stale printed-page coverage")
    from editorial_audit import editorial_audit
    from formal_audit import check_formal
    editorial = editorial_audit()
    formal = check_formal()
    must(formal == read(OUT/"lean_suite_manifest.json"),"Stale Lean or release manifest")
    if "--check-report" in sys.argv:
        import csv
        with (OUT/"build/catalogue-disposition.tsv").open(encoding="utf-8", newline="") as catalog_file:
            tsv=list(csv.DictReader(catalog_file,delimiter="\t"))
        ledger=read(OUT/"build/catalogue-reconciliation.json")["entries"]
        columns={"registro":"catalogue","id":"id","nombre":"title","estado_original":"recorded_status","tratamiento":"disposition",
                 "artículo":"article","ancla":"tex_anchor","módulo":"lean_evidence","alcance":"location_note"}
        must(len(tsv)==len(ledger) and all(t=={c:r.get(k,"") for c,k in columns.items()} for t,r in zip(tsv,ledger)),
             "Historical catalogue export differs from the individually reviewed records")
        report = readtxt(OUT/"SUITE_V2_FINAL_REPORT.md")
        for path, digest in formal["release_sha256"].items():
            row = f"| [{path}]({path}) | `{digest}` |"
            must(report.count(row) == 1, "Missing or stale published checksum "+path)
        total = sum(len(r["declarations"]) for r in formal["new"].values())
        must(f"{len(formal['new'])} módulos y {total} declaraciones" in report,
             "Stale module count in published report")
    must(editorial == read(OUT/"build/editorial-audit.json") or
         json.loads(json.dumps(editorial)) == read(OUT/"build/editorial-audit.json"),"Stale editorial audit")
    vis = read(OUT/"build/clean-visual-comparison.json")
    for doc, rel in DOCS.items():
        archive = OUT/rel/"en"/("arxiv_"+doc+"_en_source.tar.gz")
        must(vis[doc]["archive_sha256"]==sha(archive) and
             len(vis[doc]["raster_sha256"])==result[doc+"_en"]["pages"],"Raster comparison "+doc)
    dump(OUT/"build/verification.json",{"status":"PASS","editions":result,
         "new_modules":len(formal["new"]),"new_declarations":sum(len(r["declarations"]) for r in formal["new"].values()),
         "complete_mathematical_coverage":formal["complete_mathematical_coverage"],"coverage_obligations":formal["coverage_obligations"],
         "scope":"Compiled declarations and release integrity. Full mathematical coverage is tracked separately."})
    for k,v in result.items():print(k,v["pages"],"pages",v["numbered_statements"],"numbered results")
    print("PASS: corrigenda, exact fractions, ancillary files, 94 archived modules,",
          len(formal["new"]),"new Lean modules, bilingual numbering, and four cleanly rebuilt packages.")


    if not formal["complete_mathematical_coverage"]:
        print("Mathematical coverage remains partial. See lean_suite_manifest.json and lean_suite/COBERTURA.md.")
        if "--require-complete" in sys.argv:
            raise SystemExit(2)
