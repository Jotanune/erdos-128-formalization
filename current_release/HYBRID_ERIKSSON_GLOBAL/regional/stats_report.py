from common import *
def main():
    adv=read(HERE/"adversaries.json");z=read(HERE/"summary.json")
    print("density",min((float(F(b[0])),k) for k,b in z["outer_density"].items()),max((float(F(b[1])),k) for k,b in z["outer_density"].items()))
    groups=[t for k in (0,1) for t in read(HERE/f"retarget_{k}.json").values()]
    print("survey",len(groups),sum(g["examined"] for g in groups),sum(g["examined"] for g in groups if g["templates"]))
    p=read(HERE/"refine.json");print("refined",sum(t["refined"] for t in p.values()),"fragments",sum(len(t["fragments"]) for t in p.values()),"closed",sum(len(t["closed"]) for t in p.values()))
    for me in ("D","E"):
        entries=[read(v) for v in HERE.glob(me+"_*_any.json")];print(me,len(entries),sum(z["seconds"] for z in entries),min(float(F(z["bound"])) for z in entries),max(float(F(z["bound"])) for z in entries),min(z["primal_residual"] for z in entries),max(z["primal_residual"] for z in entries))
    for label in ("A","B","E","EL","ER"):
        g=HERE.parent/"global"/(label+"_489_20000.json")
        if g.exists():
            a=read(g);print(label,[a[k] for k in ("physical_rows","psd_blocks","seconds","s","normalized_numerical_dual_ceiling","residual_primal","max_scalar_violation")])
    for key,p in adv["round3_jointlaw_cuts_43_small.json"]["rows"].items():print(key,p)
if __name__=="__main__":main()
