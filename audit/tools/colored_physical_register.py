"""Cross the two original side/group/flag lists with their physical constructors."""
from collections import Counter
import json
from colored_fixed_records import BASE,sha
from colored_scalar_records import receipt as scalar_receipt
from colored_fixed_records import receipt as fixed_receipt
from colored_feature_records import receipt as feature_receipt
from colored_interval_records import receipt as interval_receipt

def register():
    root=BASE/"build"
    legacy=root/"colored-linear-recipes.json";d=json.loads(legacy.read_bytes())
    kinds={"scalar":(scalar_receipt,"colored-scalar-records.json"),"fixed":(fixed_receipt,"colored-fixed-records.json"),
           "feature":(feature_receipt,"colored-feature-records.json"),"interval":(interval_receipt,"colored-interval-records.json")}
    part={name:fn() for name,(fn,_) in kinds.items()}
    for name,(_,f) in kinds.items():assert json.loads((root/f).read_bytes())==part[name]
    names={"fixed":set(part["fixed"]["counts"]),"feature":set(part["feature"]["totals"]),"interval":set(part["interval"]["counts"]),
           "scalar":{"x_lo","x_hi","ilo","ihi","jlo","jhi","Clo","Chi","Plo","Phi","Ll","Lh","B09","z_lo","z_hi"}}
    assigned={n:k for k,items in names.items() for n in items}
    assert len(assigned)==sum(map(len,names.values())) and assigned.keys()==d["used_row_names"].keys()
    weights=Counter();cases={}
    for label,record in sorted(d["proofs"].items()):
        counter=Counter();count=0;slots=[]
        for side,groups in enumerate(record["sides"]):
            observed=set()
            for group,row in groups.items():
                flags=[j for j,_ in row["weights"]]
                assert len(flags)==len(set(flags))
                locations={(int(group),j) for j in flags}
                assert locations.isdisjoint(observed);observed.update(locations)
                counter[assigned[row["name"]]]+=len(flags);count+=len(flags)
            slots.append(len(observed))
        assert slots==record["nonzero"]
        cases[label]=dict(certificate_sha256=record["sha256"],phase=record["phase"],regime=record["regime"],
            sides=slots,by_mechanism=dict(counter),distinct_active=count)
        weights.update(counter)
    assert weights["scalar"]==part["scalar"]["active"]
    assert weights["fixed"]==part["fixed"]["fixed"]+part["fixed"]["anchored"]
    assert weights["feature"]==part["feature"]["active"]
    assert weights["interval"]==part["interval"]["products"]+part["interval"]["wedges"]
    assert sum(weights.values())==d["nonzero_multipliers"]
    return dict(cases=cases,families={k:sorted(v) for k,v in names.items()},counts=dict(weights),
        active=sum(weights.values()),sources={p.name:sha(p) for p in (legacy,*(root/f for _,f in kinds.values()))},
        scope="Physical row formulas, interval data, signs, branches and active locations. The register does not certify the sum of the closed dual.")
if __name__=="__main__":
    d=register()
    (BASE/"build/colored-physical-register.json").write_text(json.dumps(d,indent=2)+"\n",encoding="utf-8")
    print(len(d["cases"]),sum(map(len,d["families"].values())),d["active"])
