"""Direct selectors for the old programs, binary arrays, tables and case proofs."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from zipfile import ZipFile
from pypdf import PdfReader
from catalogue_checkpoint_evidence import archive,identity,text_object

# Each range identifies the computation or derivation in the attached object;
# it does not assert that a program was re-run or that a historical input is exhaustive.
SECTIONS={
 "A01":("GRZC",129,149),"A02":("GRZC",153,181),"A03":("GRZF",41,85),
 "A04":("FLP",3,31),"A05":("FRACTLP",14,44),"ALG03":("CUBCO",41,84),
 "ALT01":("VOLDQ",2,11),"BN01":("BIN5",45,85),"BN02":("BINF",30,71),
 "BN03":("BIN7",16,50),"BN04":("BINP",8,49),"C02":("HEIGHT",46,87),
 "DS01":("DS32",5,26),"DS05":("DS34C",46,83),"DS06":("DS34C",46,83),
 "H10":("ATLAS11",1,22),"PB02":("DIAG123",1,16),"R07":("D7AUD",5,21),
 "R14":("D7L",11,36),"RB04":("R2FGEN",10,56),"RB05":("R2FGEN",58,71),
 "RS01":("SUPG",15,30),"RS02":("SUPG",31,46),"RS07":("SUP4C",108,143),
 "SS54":("SU41",32,110),
}
FIELDS={
 "ALG01":("MFA1",["facets","generators","target"]),"ALG02":("MFA1",["branches","facets","generators"]),
 "ALT02":("V111OUT",["status","pattern","threshold"]),"ALT03":("V111IN",["pattern","facets","monomials"]),
 "ALT04":("VDEGOUT",["status"]),"E702":("EFCT",["laws_checked","exact_entry_comparisons","producer_evaluator_or_optimizer_imported"]),
 "E703":("EFRT",["four_PSD_fail_by_exact_rational_vectors","no_full_PSD_feasibility_claim"]),
 "E705":("EFCOM",["supports_checked","all_sixteen_support_values_exactly_positive_by_direct_traces_localizers_and_coefficients"]),
 "NR01":("MGNUMM",["region","density_branch","band_guard_is_not_only_a_mixture_mean_bound"]),
 "NR02":("MGHEX",["scaled_constraint_duals_float","no_exact_feasibility_region_exclusion_or_universal_solution_claim"]),
 "PB01":("POL112",["box","tables","FX_guard_received_without_recalculation","arithmetic_pass"]),
 "RB06":("R2F22",["all_source_auxiliary_slopes_nonpositive","every3759_SOC_direction_exact_dual_cone"]),
 "SM02":("VEGSMQ",["status","scope","model"]),"SM05":("R157R",["status","reason_unknown","scope","universal_solution"])
}
def receipt(k,card):
    refs={r["id"]:r for r in card["listed_sources"]}
    def data(ident):
        l,p,*_=identity(refs[ident])
        return archive(l).read(p)
    def base(ident):return dict(id=ident,source_sha256=refs[ident]["sha256"],member=refs[ident]["ruta"])
    if k in SECTIONS:
        ident,a,b=SECTIONS[k];l,p,*_=identity(refs[ident])
        lines=text_object(l,p);b=min(b,len(lines))
        assert a<=b
        snippet="\n".join(lines[a-1:b])
        return dict(**base(ident),lines=[a,b],excerpt_sha256=sha256(snippet.encode()).hexdigest())
    if k in FIELDS:
        ident,keys=FIELDS[k];d=json.loads(data(ident));sel={}
        for x in keys:
            v=d[x]
            if isinstance(v,(str,bool,int,float,type(None))) and len(str(v))<160:
                sel[x]=dict(value=v)
            else:sel[x]=dict(length=len(v),json_sha256=sha256(json.dumps(v,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()).hexdigest())
        return dict(**base(ident),fields=sel)
    if k=="F14":
        doc=json.loads(data("MTFW"));assert doc["status"]=="finite_verification_only"
        r=doc["results"]
        assert [x["n"] for x in r]==list(range(3,19)) and r[-1]["sha256_graph6"]==refs["MTF18"]["sha256"]
        assert all(x["max_witness_edges"]<=x["threshold"] for x in r)
        return dict(**base("MTFW"),orders={str(x["n"]):{"graphs":x["graphs"],"threshold":x["threshold"],"max_witness_edges":x["max_witness_edges"]} for x in r},completeness=doc["completeness"])
    if k=="F15":
        counts=[refs[f"MARK{j}N"]["bytes"] for j in (3,4,5)]
        assert counts==[1337848]*3
        slots=[refs[f"MARK{j}W"]["bytes"]//(4*counts[0]) for j in (3,4,5)]
        assert slots==[8,64,64] and all(x*4*counts[0]==refs[f"MARK{j}W"]["bytes"] for j,x in zip((3,4,5),slots))
        return dict(metric="Rows in the byte counts and little-endian 32-bit mask slots per row",rows=counts[0],slots=slots,arrays=[base(f"MARK{j}{suffix}") for j in (3,4,5) for suffix in ("N","W")])
    if k=="LP04":
        with ZipFile(BytesIO(data("RZPAQ"))) as v:
            doc=v.read("comments.pdf")
        digest=sha256(doc).hexdigest()
        assert digest=="b3164877318ebacc365a49ee60ee2d3628cc4562108bc0a7af17692298f5336d"
        pdf=PdfReader(BytesIO(doc))
        return dict(**base("RZPAQ"),nested="comments.pdf",nested_sha256=digest,pages={str(i):sha256(pdf.pages[i-1].extract_text().encode()).hexdigest() for i in [1,2]},matrix=base("RZMAT"))
    if k=="SM01":
        cs={ident:Counter(json.loads(q)["event"] for q in data(ident).splitlines())["candidate"] for ident in ["N20A","N20B","N20C"]}
        assert list(cs.values())==[34,4,8] and sum(cs.values())==46
        return dict(event="candidate",per_input=cs,inputs=[base(k) for k in cs])
    if k=="SM03":
        text=data("N20Z").decode().splitlines();a=sum("(assert " in row for row in text);m=sum("model-add" in row for row in text)
        assert [a,m]==[4506,190]
        return dict(**base("N20Z"),assertions=a,assigned_edges=m,assessment="the original checkpoint reports 257 false constraints for this particular assignment")
    if k=="VQ04":
        rows={}
        for ident in ["RIG43C","RIG11C","RIG13C"]:
            d=json.loads(data(ident));rows[d["threshold"]]=d["winner"]["bound"]
            assert len(d["vertices"])==11 and len(d["labels"])==11
        assert rows=={"43/125":"241/12500","11/32":"5/256","13/38":"3/152"}
        return dict(threshold_to_cost=rows,inputs=[base(s) for s in ("RIG43C","RIG11C","RIG13C")])
    return None
