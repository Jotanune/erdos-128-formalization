"""Cross the three concrete Lean frontier instances with the primary cell and cut tables."""
import hashlib
import json
import re
from pathlib import Path
from site_law_instances import ROOT, PINS, check, generated, leaf_source, reconstruct, witness

DIR=ROOT/"lean_suite"
P="SparseHalfSuite.OneSite."
READER_HASHES={
 "Parameters":"6020046fc5811ac3545a941d980ab2b08b771969ed5438c72b53dd9496ae2661",
 "Rows":"e102bae9e9229f29a943c4918b215c8a91d3b7d3e46c0abff3c3223dc0018931",
 "Reader":"149777e5da4f8ce4eb8f76b23a5f1dad34d0d3acf55e57bf47dbf4d86812d340",
 "Transport":"76983208615a278db4e9f8b824518e7419d1a0179068b992634da38ff32e6131",
 "Network":"8764504e811b1947b1004103ffcb57d25724476f13388f26dda7c258accee857",
 "Complete":"671d189c2ee587a0e80e3ad051df4627e77c14dcceb5569b521b6f7acef86d7a",
}
DEFS={"Main_WitnessSiteParameters":{"params","cellFor"},"Main_WitnessSiteRows":{"rows","upperValue"},
      **{"Main_WitnessSiteData"+str(i):{"data"} for i in range(3)}}
STANDARD={"propext","Classical.choice","Quot.sound"}

def expected_axioms():
    # Each finite-instance equality is reduced by the kernel on the archived literals.
    return {},set()

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def checksum(rows):
    return hashlib.sha256(json.dumps(rows,default=str,separators=(",",":")).encode()).hexdigest()

def verify():
    laws=reconstruct()
    expected,consequences=expected_axioms()
    native=consequences|set(expected.values())
    checked={}
    examples=[]
    for i,rec in enumerate(laws):
        archived=rec["source"];law=rec["law"];atoms=rec["atoms"]
        D,ship,cuts=witness(atoms)
        stable=[(7,7,56,128),(6,6,56,64),(9,8,57,512)][i]
        actual=(len(atoms),len({(v['d'],v['w']) for v in atoms}),len(rec['slacks']),len(cuts))
        check(stable==actual and str(min(rec["slacks"]))==law["minimum_row_slack"] and min(cuts)==0,str(i))
        for kind,s in (("Data",generated(rec,i)),("Leaf",leaf_source(i))):
            name="Main_WitnessSite"+kind+str(i)
            check((DIR/(name+".lean")).read_text("utf8")==s,name+" generated source")
        examples.append(dict(origin=archived["parent"],leaf=archived["leaf"],path=archived["path"],box=law["box"],
            mass_band=law["mass_band"],neighbour_case=archived["point_box_lp"]["neighbour_case"],
            sites=actual[0],positions=actual[1],rows=actual[2],cuts=actual[3],minimum_row_slack=str(min(rec["slacks"])),
            demand=law["demand"],deficit="0",coefficient_matrix=checksum(rec["tables"]),row_slacks=checksum(rec["slacks"]),
            cut_slacks=checksum(cuts),flow_denominator_units=str(D),flow_numerators=checksum(ship),
            physical=P+f"Leaf{i}.feasible"))
    for s,h in READER_HASHES.items():
        check(sha(DIR/("Main_WitnessSite"+s+".lean"))==h,s+" primary formula or statement changed")
    for s in list(READER_HASHES)+[kind+str(i) for i in range(3) for kind in ("Data","Leaf")]:
        name="Main_WitnessSite"+s;p=DIR/(name+".lean");obj=p.with_suffix(".olean");rp=DIR/"receipts"/(name+".json")
        note=json.loads(rp.read_bytes());src=p.read_text("utf8")
        check(note['source']==sha(p) and note['olean']==sha(obj) and note['module']==name,name)
        edges=re.findall(r"^import ([\w.]+)$",src,re.M); actual_deps={dep:sha(DIR/(dep+".olean")) for dep in edges if (DIR/(dep+".lean")).is_file()}
        check(note["threads"]==1 and note["timeout_seconds"]==60 and 0<note["seconds"]<60 and "4.21.0" in note["version"] and
              actual_deps==note["local_import_sha256"],name+" toolchain and imports")
        queries=set(re.findall(r"^#print axioms ([\w.]+)$",src,re.M));decls={}
        for decl,ax in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",note["output"],re.S):
            trust={v.strip() for v in ax.replace("\n"," ").split(",") if v.strip()};trust.discard("")
            check(trust==STANDARD|({"Lean.ofReduceBool"} if decl in native else set()),decl+" trust")
            decls[decl]=sorted(trust)
        check(queries==decls.keys() and bool(queries),name+" printed declarations")
        checked[name]=dict(source=note["source"],object=note["olean"],receipt=sha(rp),seconds=note["seconds"],
            imports=actual_deps,declarations=decls)
    check(sum(v["cuts"] for v in examples)==704 and sum(v["rows"] for v in examples)==169,"frontier coverage")
    return dict(result="verified",theorem=P+"three_frontier_laws",primary_sha256=PINS,
        numerical_evaluation="Lean 4.21.0 kernel reduction on all three original finite instances",
        transport_scope="Pointwise rational capacities, saturated rational marginals and Hall inequalities for every subset",
        instances=examples,modules=checked,compiled_sites=expected,compiled_consequences=sorted(consequences),
        external_mathematical_hypotheses=[])

if __name__=="__main__":
    result=verify()
    (ROOT/"build/site-law-instances.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n","utf8",newline="\n")
    print("3 certified laws, 169 exact row slacks, 704 transport cuts")
