"""Trace older uniform cut thresholds to their printed numerical statement and to the public bound."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
from catalogue_review_records import INDEX, reference
from census import OUT

SCALES={
    "CD05":"1/40","C249":"249/10000","C24889":"24889/1000000","C248":"31/1250",
    "UMBRAL-123-5000":"123/5000","UMBRAL-307-12500":"307/12500",
    "UMBRAL-491-20000":"491/20000","UMBRAL-1227-50000":"1227/50000",
    "UMBRAL-2453-100000":"2453/100000"
}

def forest_location():
    loc={}
    for lang in ("en","es"):
        p=OUT/"main_paper"/lang/("main_"+lang+".tex")
        lines=p.read_text("utf-8").splitlines()
        a=next(i for i,s in enumerate(lines) if r"\label{t:forest}" in s)
        b=next(j for j in range(a+1,len(lines)) if r"\end{theorem}" in lines[j])
        statement="\n".join(lines[a:b+1]);assert "49/2000" in statement
        loc[lang]=dict(file=p.relative_to(OUT).as_posix(),line=a+1,sha256=sha256(statement.encode()).hexdigest())
    return loc

def weaker_bounds():
    rr=json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    loc=forest_location()
    outputs={}
    for r in rr:
        short=r["id"].removeprefix("MONCOT-")
        if not (r["id"].startswith("MONCOT-") and short in SCALES):continue
        f=SCALES[short]
        assert f in r["enunciado"] and Fraction(f)>Fraction(49,2000)
        refs=[]
        for raw in r["fuentes"]:
            if Path(raw.get("ruta","")).suffix.lower() not in {".md",".tex",".json"}:continue
            ref=reference(raw)
            if not ref:continue
            p=Path(ref["path"])
            if p.stat().st_size>500_000:continue
            for n,t in enumerate(p.read_text("utf-8-sig").splitlines(),1):
                if f in t:
                    refs.append(dict(**ref,line=n,literal=t[:660]))
                    break
        assert refs,short
        outputs[r["id"]]=dict(disposition="consecuencia numérica de la cota universal del artículo",article="main",
            primary_document=refs[0]["path"],primary_sha256=refs[0]["sha256"],primary_lines=refs,
            primary_bilingual_paragraph=loc,tex_anchor="t:forest",strict_upper_bound_comparison=["49/2000",f],
            strict_numerator_difference=str(Fraction(f)-Fraction(49,2000)),historical_statement=r["enunciado"],
            historical_hypotheses=r["hipotesis"],historical_status=r["estado"],
            historical_dependencies=r["dependencias"],historical_limitations=r["limitaciones"],
            location_note="El ámbito ponderado enunciado está incluido en el del teorema universal; el nuevo techo es estrictamente inferior al archivado. Se conserva por separado el estatuto de su derivación histórica.",
            new_proof_validation=False)
    assert len(outputs)==len(SCALES)
    return outputs

if __name__=="__main__":
    print(len(weaker_bounds()))
