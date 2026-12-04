from pathlib import Path
import os,json,shutil,hashlib,sys,math
from fractions import Fraction as F
for t in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[t]="3"
HERE=Path(__file__).resolve().parent;H=HERE.parent
def read(p):return json.loads(p.read_bytes())
def main(target,label,guards,mode="retarget"):
    b=F(target);code=str(b).replace("/","d");D=HERE/label;D.mkdir(exist_ok=True)
    pack=H/"c2_marked"/(mode+"_"+code+".json");cross=H/"c2_marked"/("external_counter_"+mode+"_"+code+".json")
    a=read(pack);c=read(cross);g=H/"margin"/"closure489"/guards
    assert F(read(g).get("target",read(g).get("threshold")))==b and c["dual_sha"]==hashlib.sha256(pack.read_bytes()).hexdigest()
    assert c["columns"]==a["ceilings"] and len(c["columns"])==410 and c["differences"]==0 and F(a["worst"])<0
    hashes={}
    for path in (pack,cross,g):
        d=D/path.name
        if d.exists():assert d.read_bytes()==path.read_bytes()
        else:shutil.copyfile(path,d)
        hashes[d.name]=hashlib.sha256(d.read_bytes()).hexdigest()
    out=dict(strict=True,target=str(b),decimal=str(float(b)),status="demostración física más certificado racional; formalización integral pendiente",maximum=a["worst"],num_types=410,hashes=hashes)
    p=D/"FREEZE.json"
    if p.exists():assert read(p)==out
    else:p.write_text(json.dumps(out,indent=2),"utf8")
    N=list(map(F,c["columns"]));den=math.lcm(*(z.denominator for z in N));m=max(N)*den
    template=(HERE/"Columns489.lean").read_text("utf8").replace("HybridBand489","HybridTight"+code.split("d")[0])
    sur=template[:template.index("def columns")]+ "def columns : List Int := ["+",\n".join(str(int(v*den)) for v in N)+"]\ndef denominator : Nat := "+str(den)+"\ndef worst : Int := "+str(int(m))+"\n"+template[template.index("theorem number_of_types"):]
    (HERE/("Tight"+code.split("d")[0]+".lean")).write_text(sur,"utf8")
    sys.path.insert(0,str(H/"audit"));src=(H/"audit"/"example_certificate.py").read_text("utf8")
    for record in c["params"]:
        if record["cap"]!="3197/10000":continue
        mod="Tight"+code.split("d")[0]+("Linear" if record["family"]=="e2lin" else "Square")
        s=src.replace('here=Path(__file__).resolve().parent','here=destination')
        s=s.replace('F(489,20000),F(0),F(1,8),F(1,4),F(3197,10000)', 'parameters').replace('RegionalExample.lean',mod+'.lean').replace('regional_example.json',mod+'.json').replace('HybridEriksson','HybridEriksson.'+mod)
        exec(compile(s,mod,"exec"),dict(__file__=str(HERE/"freeze_tight.py"),parameters=(b,*(F(record[k]) for k in ("d","k","lam","cap"))),destination=HERE))
    print(out)
if __name__=="__main__":main(*sys.argv[1:])

