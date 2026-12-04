from pathlib import Path
import os,json,re
for n in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[n]="1"
P=Path(__file__).resolve().parent
def split():
    p=P/"GramFamilyData.lean";t=p.read_text(encoding="utf-8")
    if "def lookup0_0" in t:(P/"GramFamilyInput.txt").write_text(t,encoding="utf-8")
    else:t=(P/"GramFamilyInput.txt").read_text(encoding="utf-8")
    lines=t.splitlines();lookups=[x for x in lines if x.startswith("def lookup")];vec=[x for x in lines if x.startswith("def gram_")]
    assert len(vec)==360
    def write(m,imports,body):
        (P/(m+".lean")).write_text("\n".join(["import "+x for x in imports]+["namespace HybridFiniteLift.Grams","set_option maxRecDepth 100000"]+body+["end HybridFiniteLift.Grams"])+"\n",encoding="utf-8")
    write("GramLookupData",["GramFamilyCore"],lookups)
    mods=["GramLookupData"]
    for ix in range(0,len(vec),40):
        m="GramRecipes"+str(ix//40)
        body=[line.removesuffix("⟩")+",by decide⟩" for line in vec[ix:ix+40]]
        write(m,["GramLookupData"],body);mods.append(m)
    body=[x for x in lines if x.startswith(("def active","theorem actual_count"))]
    write("GramFamilyData",mods[1:],body);mods+=["GramFamilyData","AllGrams243"]
    (P/"gram_modules.json").write_text(json.dumps(["GramFamilyCore"]+mods,indent=2),encoding="utf-8")
    print(" ".join(["GramFamilyCore"]+mods))
if __name__=="__main__":split()

