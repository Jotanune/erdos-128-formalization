from common import *
def build():
    rec={}
    for cfg in ("A","B","E","EL","ER"):
        name=f"{cfg}_489_20000";rec[cfg]=rd(name+".json");path=D/(name+"_exact_columns.json")
        if path.exists():rec[cfg]["rounded_Gram_ceiling"]=rd(path.name)["display"]
    e=rd("master_EG_489_20000_receipt.json");rec["degree_augmented"]=dict(ceiling=e["display"],rounds=e["rounds"],seconds=e["seconds"])
    ab=rd("archival_columns.json")
    for cfg in ("original","target","cap_target"):rec[cfg]={k:v for k,v in ab[cfg].items() if k!="columns"}
    split=rd("density_split.json");r=rd("separation.json")
    for key in ("high_slack","low_slack","delta","density"):split[key+"_dec"]=float(F(split[key]))
    g=rd("physical_gate.json")
    rec["standalone_witnesses"]=dict(tests=sum(t["tests"]*2 for vv in g["graphs"].values() for t in vv),geometries=len(g["graphs"]),seconds=g["seconds"])
    rec["dstar"]={k:v for k,v in split.items() if k!="observations"}
    if (D/"ablation_fixed_weights.json").exists():
        for key,path in (("fixed_weights_native","ablation_fixed_weights.json"),("frozen_native","global_reweight_12387_500000_receipt.json"),("frozen_hybrid","hybrid_24773_1000000_receipt.json"),("native_reoptimized_at_hybrid_threshold","master_A_24773_1000000_receipt.json")):
            item=rd(path);rec[key]={f:v for f,v in item.items() if f!="columns"}
    write("ablation.json",rec)
if __name__=="__main__":build()

