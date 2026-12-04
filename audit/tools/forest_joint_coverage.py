"""Count only distinct historical leaves with checked source and Lean receipts."""
from hashlib import sha256
import json
from forest_joint_panels import BASE
from forest_joint_tables import validate as singles
from forest_joint_packed import validate as packed
from forest_correlated_tables import validate as correlated

RECEIPT=BASE/"build/forest-joint-coverage.json"

def summary():
    modules={}
    for prefix in ("Main_ForestJointLeaf","Main_ForestJointPacked","Main_ForestCorrelated"):
        for p in (BASE/"lean_suite").glob(prefix+"*.lean"):
            rec=json.loads((BASE/"lean_suite/receipts"/(p.stem+".json")).read_bytes())
            assert rec["source"]==sha256(p.read_bytes()).hexdigest()
            assert rec["olean"]==sha256(p.with_suffix(".olean").read_bytes()).hexdigest()
            modules[p.stem]={"source":rec["source"],"declarations":rec["output"]}
    a=singles(modules);b=packed(modules);c=correlated(modules)
    from forest_joint_tables import records
    assert not {r["event"] for r,_ in records()} & set(c["events"])
    from forest_joint_packed import batches
    from forest_direct_cor_delivery import coverage as correlated_direct
    from forest_direct_cor_treereceipts import coverage as historical_trees
    from forest_joint_clip_delivery import coverage as joint_clips
    known={row["event"] for row,mod in records() if mod[0] in a["modules"]} | set(c["events"])
    for blk in b["blocks"]:
        for rows,(name,_,_) in batches(blk):
            if name in b["modules"]:
                ids={row["event"] for row in rows}
                assert len(ids)==len(rows) and not ids & known
                known.update(ids)
    direct=correlated_direct()
    trees=historical_trees()
    dc=set(direct["events"])
    tc=set(trees["events"])
    assert not dc & known and not tc & known
    overlap=dc & tc
    trees=dict(trees,events=sorted(tc-dc),leaves=len(tc-dc),also_direct=sorted(overlap))
    clipped=joint_clips(known | dc | tc)
    from forest_joint_hull_delivery import coverage as joint_hulls
    from forest_direct_cor_register import collect as direct_register
    fibers=joint_hulls(known | dc | tc | set(clipped["events"]))
    reg=direct_register()
    listed=set(reg["events"])
    assert dc|tc <= listed and listed.isdisjoint(known | set(clipped["events"]) | set(fibers["events"]))
    extra=sorted(listed-(dc|tc))
    extra_group=dict(events=extra,leaves=len(extra),modules={n:m["declaration"] for n,m in reg["tables"].items()},
                     boxes=len({tuple(reg["events"][e]) for e in extra}))
    from forest_native_register import build_index
    native=build_index()
    all_native=set(native["events"])
    assert not all_native & listed
    earlier=known|set(fibers["events"])|set(clipped["events"])
    from forest_vector_delivery import coverage as common_rows
    shared=common_rows()
    common_ids=set(shared["events"])-earlier
    common_group=dict(events=sorted(common_ids),leaves=len(common_ids),modules=shared["modules"],
                      boxes=len({shared["events"][e] for e in common_ids}),replayed_boxes=shared["boxes"])
    from forest_vector_last import coverage as tail_coverage
    tail=tail_coverage()
    tail_ids=tail["events"]-earlier-common_ids
    tail_group=dict(events=sorted(tail_ids),leaves=len(tail_ids),modules=tail["modules"],
                    boxes=len(tail_ids),replayed_rows=tail["rows"],joined_parents=tail["joined"])
    native_only=sorted(all_native-earlier-common_ids-tail_ids)
    # Replaying a dual row on a box already handled by a different mechanism
    # contributes to the number of degree tests, but not to the total leaf union.
    unique_dual=all_native-known
    en=degree=0
    workload={}
    for module in native["modules"]:
        for e,cells in module["workloads"].items(): workload.setdefault(int(e),cells)
    for e in unique_dual:
        d,g=workload[e]
        degree+=d;en+=g
    native_group=dict(events=native_only,leaves=len(native_only),boxes=len(native_only),replayed=len(all_native),
                      already_covered=len(all_native)-len(native_only),additional_replays=len(unique_dual),degree_intervals=degree,energy_intervals=en,receipts=native["modules"],
                      native_manifest_sha256=native["native_manifest_sha256"])
    new=a["leaves"]+b["leaves"]+c["leaves"]
    return dict(single=a,packed=b,correlated=c,additional_distinct=new+len(native_only),replayed=a["replayed"]+b["leaves"]+c["leaves"]+len(unique_dual),
                degree_intervals=a["degree_intervals"]+b["degree_intervals"]+c["degree_intervals"]+degree,
                energy_intervals=a["energy_intervals"]+b["energy_intervals"]+c["energy_intervals"]+en,
                direct_correlated=direct,clipped_historical=trees,clipped_joint=clipped,clipped_joint_hulls=fibers,shared_centered_hulls=common_group,last_centered_rows=tail_group,direct_remaining_rows=extra_group,compiled_joint_rows=native_group,
                total_distinct=29168+24+1500+18897+13130+new+len(listed)+clipped["leaves"]+fibers["leaves"]+len(common_ids)+len(tail_ids)+len(native_only))

if __name__=="__main__":
    data=summary()
    RECEIPT.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print({k:v for k,v in data.items() if not isinstance(v,dict)})
