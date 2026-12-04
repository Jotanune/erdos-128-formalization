from joint import *
sys.path.insert(0,str(HERE.parent/"structural"))
from degree_products import degree_pair_rows as iter_degree
# A smaller set of columns is never used for acceptance: both type spaces are priced in full.
if __name__=="__main__":
    import joint,inspect
    txt=inspect.getsource(solve_joint)
    txt=txt.replace("rows8=list(range(len(l8)))","rows8=[i for i,t in enumerate(l8) if t[0]!='degree']").replace("rows6=list(range(len(bank)))","rows6=list(range(len(bank)))")
    txt=txt.replace("[:25]","[:80]").replace("if not new:break","score8=S@q; add8=[i for i in np.argsort(score8) if i not in set(rows8) and score8[i]<s.fun-1e-8][:30]\n        rows8+=add8\n        if not new and not add8:break")
    txt=txt.replace('"joint_"+key','"deep_"+key').replace('"cert_joint_"+key','"cert_deep_"+key')
    def extended(b):
        yield from r8(b)
        for tag,arr,den in iter_degree():
            yield ("degree",tag),np.array([F(int(v),den) for v in arr],dtype=object)
    env=dict(vars(joint));env["r8"]=extended;exec(txt,env)
    warnings.filterwarnings("ignore",message="Unrecognized options.*")
    for key in sys.argv[1].split(","):env["solve_joint"](key,int(sys.argv[2]))
