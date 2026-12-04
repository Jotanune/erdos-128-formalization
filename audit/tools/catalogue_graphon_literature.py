"""Audit the archived Lovász--Szegedy claims with their exact guards."""
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import product
import json
from zipfile import ZipFile
from pypdf import PdfReader
from census import OUT
from catalogue_selected_support import SHELF

CASES={
"LS01":([4],"Lemma 3.1","lema histórico con cuantificación suplementaria","El lema impreso de regularidad débil se da para una función escalonada. Para la media condicionada y el exponente con varianza inicial, cada discrepancia rectangular >η aumenta en más de η² la energía de proyección y cada bisección por ambos conjuntos multiplica por hasta cuatro el número de celdas."),
"LS02":([5,6],"Lemma 4.1","referencia externa cotejada","El escalar pequeño se prueba sólo contra los vectores del conjunto siguiente de prueba. Los fi pueden elegirse uno a uno en los conjuntos anteriores."),
"LS03":([7,8],"Theorem 5.1","referencia externa cotejada","Compacidad del cociente de grafones por distancia de corte cero. Es una entrada externa del argumento público de la ventana en el artículo de rigidez."),
"LS04":([8,9],"Lemma 5.2","referencia externa cotejada","Los dos errores admiten sortear niveles distintos: se obtiene cercanía en corte a W' y cercanía L1 de éste a una función escalonada. La operación de realinear los representantes y una pequeña holgura permiten usar una cubierta abierta en la métrica cociente."),
"LS05":([4],"cut norm","corrección del signo verificada en la publicación archivada","Para un kernel firmado de rango uno con dos clases iguales de signos opuestos se obtiene c=1/4, H=1 y a=L=1. La cota impresa de factor uno no admite su uso en esa generalidad. El factor cuatro surge de descomponer cada función de prueba firmada en dos partes positivas."),
"LS06":([9,10],"Theorem 6.1","diagnóstico de la prueba impresa y rama más débil archivada","El expediente separa el antecedente indicado en 6.1(a) de la estimación establecida por capas y Markov, que exige η≤s³/8 para obtener diámetro s fuera de masa s. El diagnóstico no refuta el enunciado impreso."),
"LS07":([9,10,11],"Theorem 6.1","referencia externa cotejada","En el apartado (b) se precisan simultáneamente masa excepcional ≤(ε/5)^4 y diámetro de dos pasos ≤(ε/5)^2."),
"LS08":([12],"Proposition 7.1","corrección del signo verificada en la publicación archivada","El cálculo esférico del núcleo de dos pasos de hemisferios requiere dividir el ángulo por 2π. En los antípodas el valor real es cero y la fórmula impresa da −1/2. Esta corrección no decide por sí sola el enunciado extremal de la proposición."),
"LS09":([9,12,13],"Theorem 7.2","lema histórico con cuantificación suplementaria","El tamaño m≥8k/δ se obtiene de un argumento de ocupación distinto. La masa media de celdas no alcanzadas es a lo sumo k/m; Markov la deja por debajo de δ/2 con probabilidad ≥3/4. Añadida la masa excepcional δ/2, la distancia al centro más cercano y la desigualdad triangular ponen los diámetros fuera de esa masa dentro del apartado 6.1(b)."),
"LS10":([12,13],"Theorem 7.2","diagnóstico de la prueba impresa y rama más débil archivada","En la prueba la masa de las celdas no alcanzadas controla la excepción, pero la unión que el texto llama excepcional usa el índice complementario. La cota ε²/5 tampoco implica la guarda de masa (ε/5)^4. El estatus del enunciado se distingue del de ese argumento."),
}

def graphon_claims():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    ref=next(r for r in cards["checkpoint/LS03"]["listed_sources"] if r["id"]=="COMPGRAPH")
    with ZipFile(SHELF/"01_INVENTARIO/copias"/ref["lote"]) as book:
        raw=book.read(ref["ruta"])
    assert sha256(raw).hexdigest()==ref["sha256"]
    pdf=PdfReader(BytesIO(raw))
    rawpages={i:" ".join(pdf.pages[i-1].extract_text().split()) for i in {n for x in CASES.values() for n in x[0]}}
    out={}
    for key,(pages,marker,status,note) in CASES.items():
        rec=cards["checkpoint/"+key]
        assert ref in rec["listed_sources"] and any(marker in rawpages[n] for n in pages),key
        f=rec["statement_fields"]
        out[key]=dict(disposition=status,location_note=note,historical_status=f["estado"],
             mathematical_source=ref,historical_universe=f["universo"],historical_hypotheses=f["hipotesis"],
             historical_conclusion=f["consecuencia"],historical_restrictions=f["limitaciones"],
             source_page_numbers=pages,source_page_text_sha256={str(n):sha256(rawpages[n].encode()).hexdigest() for n in pages},
             locator=marker,public_theorem_mapping=False,new_proof_validation=False)
    assert "Voronoi" in rawpages[12] and "Voronoi" in rawpages[13]
    assert "spherical distance" in rawpages[12]
    # Rectangles in a two-block step kernel attain the norm on whole blocks by bilinearity.
    w=[1,-1]
    cuts=[sum(Fraction(x*y*w[i]*w[j],4) for i,x in enumerate(a) for j,y in enumerate(b))
          for a in product((0,1),repeat=2) for b in product((0,1),repeat=2)]
    trace=sum(Fraction(w[i]*w[j]*w[j]*w[k]*w[k]*w[l]*w[l]*w[i],16)
              for i,j,k,l in product(range(2),repeat=4))
    assert max(map(abs,cuts))==Fraction(1,4) and trace==1
    out["LS05"]["independent_signed_kernel"]={"areas":["1/2","1/2"],"matrix":[[1,-1],[-1,1]],"cut":"1/4","four_cycle":"1","L1":"1","sup_norm":"1"}
    out["LS03"].update(article="rigidity",public_theorem_mapping=True,external_hypothesis="cut_distance_compactness")
    public = {}
    for lang, phrase in (("en", "We use compactness of graphons"), ("es", "Usamos la compacidad de los grafones")):
        path = OUT / "companions/companion_02_rigidity" / lang / f"rigidity_{lang}.tex"
        lines = [(i, s) for i, s in enumerate(path.read_text(encoding="utf-8").splitlines(), 1) if phrase in s]
        assert len(lines) == 1
        number, line = lines[0]
        public[lang] = dict(file=path.relative_to(OUT).as_posix(), line=number, paragraph_sha256=sha256(line.encode()).hexdigest())
    out["LS03"]["primary_bilingual_paragraph"] = public
    return out
