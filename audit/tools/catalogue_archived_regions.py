"""Trace selected guarded exclusions at 1/50 to the exact original sector.
The region of one source cut is preserved with the original selected representative.
"""
import json
from hashlib import sha256
from pathlib import Path
from census import OUT
from catalogue_review_records import INDEX, reference

# Primary source proof objects and case-specific formula markers, distinct from
# the ambient closure statuses. The secondary table uses different functions
# of the degrees for the last two E cases.
CASES={
 "E002":(0,8,19,"[39/100,41/100]"),"E003":(0,10,26,"[3/10,3/8]"),
 "E060":(0,7,23,"[39/100,2/5]"),"E061":(0,7,24,"[39/100,41/100]"),
 "E073":(0,4,6,"h<=67/500"),"E076":(0,4,14,"854971/4692000000"),
 "L091":(0,3,18,"3/8"),"H096":(0,5,21,"79/200"),
 "E098":(0,7,22,"1243/5000"),"E105A":(0,4,19,"[3/500,7/1000]"),
 "E112":(0,9,24,"1/120"),
 "E134":(0,97,106,"R_X>=rho"),"E135":(0,97,106,"R_X<=rho-.02"),
 "U117":(0,8,23,"D116 AND NOT E132 AND NOT E133"),
 "D5-COLLAR":(0,10,20,"400001/1000000"),"D5-ZERO":(0,9,23,"H-H0>1/20000"),
 "D5-SMALL":(0,9,21,"1/30000"),"D5-LARGE":(0,9,21,"3u^2/2"),
 "BAND-CORNER":(0,39,55,"1967269997/7570000000"),
 "BAND-ATOMS":(0,57,65,"3/20000"),"BAND-K2":(0,90,103,"1271/1000000"),
 "BAND-CONNECTED":(0,90,103,"etaY>1/4900"),
 "THREE-SIGNS":(0,8,22,"69/4480"),"D7-ERR":(0,7,18,"3t/y"),
 "R4-PAID":(0,60,78,"(5xy+4)e+20xQX+20yQY"),
 "R4-HEIGHT-DENSITY":(0,1150,1156,"29500391/142416300"),
 "R1":(0,87,100,"273/5875"),"R2":(0,6,26,"390625/4272489"),"H-CAP":(0,5,16,"17/100")
}
PUBLIC={"R1":"273/5875","R2":"K/2<h","H-CAP":"h<17/100"}

def archived_regions():
    records=json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    outputs={}
    for r in records:
        if not r["id"].startswith("REGMON-"):continue
        k=r["id"].removeprefix("REGMON-")
        if k not in CASES:continue
        index,a,b,marker=CASES[k]
        ref=reference(r["fuentes"][index])
        assert ref is not None
        p=Path(ref["path"]); ls=p.read_text("utf-8-sig").splitlines()
        b=min(b,len(ls)); passage="\n".join(ls[a-1:b])
        if marker not in passage:continue
        v=dict(primary_document=str(p),primary_sha256=ref["sha256"],
               first_line=a,last_line=b,source_formula=marker,
               passage_sha256=sha256(passage.encode()).hexdigest(),source_excerpt=passage[:3500],
               historical_hypotheses=r["hipotesis"],historical_statement=r["enunciado"],
               historical_dependencies=r["dependencias"],historical_proof=r["prueba"],
               historical_limits=r["limitaciones"],historical_grade=r["estado"],
               public_theorem_mapping=False,new_proof_validation=False)
        if k in PUBLIC:
            loc={}
            for lang in ("en","es"):
                f=OUT/"main_paper"/lang/("main_"+lang+".tex")
                hs=[(n,t) for n,t in enumerate(f.read_text("utf-8").splitlines(),1)
                    if PUBLIC[k] in t and "273/5875" in t]
                if not hs:continue
                n,t=hs[0]
                loc[lang]=dict(file=f.relative_to(OUT).as_posix(),line=n,paragraph_sha256=sha256(t.encode()).hexdigest())
            if len(loc)==2:
                v.update(disposition="alcance estructural localizado en el artículo",
                     article="main",primary_bilingual_paragraph=loc,public_theorem_mapping=True,
                     location_note="La cota de altura del corte marcado se enuncia en la sección estructural en ambos idiomas. Las descomposiciones y márgenes históricos más detallados se conservan en su pasaje propio.")
        else:
            v.update(disposition="exclusión o identidad regional conservada con el predicado de su fuente",
                location_note="El ámbito es la celda histórica a 1/50 con la misma selección de grafo y corte. "+
                 r["hipotesis"]+" La unión de las subceldas solo tiene el alcance documentado. "+r["limitaciones"])
        outputs[r["id"]]=v
    return outputs

if __name__=="__main__":
    d=archived_regions();print(len(d),sum("disposition" in t for t in d.values()))
    print("unmatched",sorted(set(CASES)-{k.removeprefix("REGMON-") for k in d}))
