"""Cross-check specific old summary propositions against the cited mathematical sources."""
from pathlib import Path
import json
from hashlib import sha256
from census import OUT
from catalogue_review_records import INDEX, reference

CASES={
"EST-02":(0,156,166,"fibras positivas", "On an exchange line","Sobre la recta",
    "El §2 identifica las cuotas de las fibras y la energía al disponer todas las aristas entre fibras; la cuantización en orden par usa un minimizador extremo. El enunciado histórico limita la equivalencia a la meta global y advierte que duplicar un sitio puede crear un pentágono duplicado."),
"EST-03":(0,62,70,"globalmente","Flipping any set","Al cambiar de orilla un conjunto",
    "El criterio por todos los volteos, el redondeo por fibra y el presupuesto total de corte se aplican al mismo corte. La conservación de i por fibras completas se refiere al valor óptimo; los detalles de las marcas y sus momentos continúan en el expediente."),
"EST-04":(0,921,930,"Los parciales son independientes","On an exchange line","Sobre la recta",
    "El §2 da primeros precios y eliminación de parciales. La identidad global de energías se obtiene por expansión cuadrática. El perfil KKT no óptimo usado para separar necesidad y suficiencia está documentado en la fuente histórica."),
"REG-R1":(1,85,96,"273/5875","cut flips and the budget","los intercambios del corte y el presupuesto",
    "Para todo mínimo orientado con las marcas de la primera raíz en un exceso estricto se deduce h>273/5875>K/2. La referencia primaria separa los signos certificados en este presupuesto de su uso posterior en once bandas."),
"REG-R2":(1,22,44,"19211462299/250000000000","eleven $x$-bands","once bandas de $x$",
    "El producto de dos triples independientes del mismo grafo da h². El informe de las bandas y sus condiciones sobre el mismo corte excluye K/2<h≤K. Las guardas de esta rama se conservan al discutir las dos celdas superiores."),
"EXT-SIGNLESS":(0,14,24,"15/94","the normalized signless operator of a blow-up","el operador sin signo normalizado",
    "Se indican por separado el techo espectral publicado 15/94 y el techo 7/50 de la prepublicación. El paso al símplex se demuestra en la sección espectral y requiere conversión adicional para obtener una mitad física."),
}

def checkpoint_summaries():
    records={r["id"]:r for r in json.loads(INDEX.read_bytes())["records"]}
    out={}
    for key,(index,a,b,marker,en,es,note) in CASES.items():
        name="CP3REF-"+key
        r=records[name]
        ref=reference(r["fuentes"][index])
        assert ref is not None
        lines=Path(ref["path"]).read_text("utf-8-sig").splitlines()
        source="\n".join(lines[a-1:b])
        assert marker in source,key
        bilingual={}
        for lang,needle in (("en",en),("es",es)):
            p=OUT/"main_paper"/lang/f"main_{lang}.tex"
            hits=[(i,x) for i,x in enumerate(p.read_text("utf8").splitlines(),1) if needle in x]
            assert len(hits)==1,(key,lang)
            n,x=hits[0]
            bilingual[lang]=dict(file=p.relative_to(OUT).as_posix(),line=n,paragraph_sha256=sha256(x.encode()).hexdigest())
        out[name]=dict(disposition="alcance estructural localizado en el artículo",
            article="main",primary_document=ref["path"],primary_sha256=ref["sha256"],
            first_line=a,last_line=b,primary_excerpt=source,primary_excerpt_sha256=sha256(source.encode()).hexdigest(),
            historical_hypotheses=r["hipotesis"],historical_statement=r["enunciado"],
            historical_description=r["prueba"],primary_bilingual_paragraph=bilingual,
            location_note=note,new_proof_validation=False)
    return out
