"""Pin aliases of the weighted formulation and marked degree restrictions."""
from hashlib import sha256
import json
from pathlib import Path
from census import OUT
from catalogue_selected_support import archived

FUND={
    "B01":("BASE",18,27,"presupuesto fijo","main","On an exchange line","Sobre la recta",
        "El redondeo por concavidad en dos coordenadas funciona con cualquier cuota fija factible. En el artículo se aplica a la media cuota; la versión general figura en Main_QuotaExtreme."),
    "B02":("BASE",28,34,"||w-w'||_1/4","main","On the closed capacity simplex","sobre el símplex cerrado de capacidades",
        "Lipschitz de constante 1/4 en la norma uno del símplex cerrado."),
    "B03":("BASE",25,34,"partes proporcionales","main","independent twins","clase de gemelos independientes",
        "La suma de masas en cada fibra conserva exactamente las cuotas y las energías en un blow-up completo por gemelos independientes. Se distingue el redondeo a orden par de la cuota con suelo en orden impar."),
    "B07":("BASE",111,118,"todos los pesos son 1/5 y beta=1/50","rigidity","complete balanced blow-up","inflado completo y equilibrado",
        "El recíproco del teorema de igualdad confirma el valor del C5 uniforme; el cálculo histórico exhibe el tipo de una ocupación extrema."),
    "B08":("M1",26,35,"p(v)>=p(u)","main","On the closed capacity simplex","sobre el símplex cerrado de capacidades",
        "El sitio donante ocupado tiene campo a lo sumo el del receptor no lleno por la primera variación de la energía."),
    "B09":("FACE",139,151,"combinación convexa de OWN canónicas","main","On an exchange line","Sobre la recta",
        "Las coordenadas parciales de cualquier óptimo tienen el mismo campo y son independientes. Transferir hasta ambos extremos descompone ese óptimo en extremos óptimos."),
    "B11":("BASE",206,215,"2/25 + 23p/25","main",r"(23/25)u+\gamma/u",r"(23/25)u+\gamma/u",
        "El término de exceso γ/u en la desigualdad actual es estrictamente positivo. Suprimirlo da la cota estricta de la ficha para cada sitio del mismo soporte mínimo."),
    "B13":("BASE",111,117,"máxima pareja independiente","rigidity",r"\beta\le\alpha(1/2-\alpha)/2",r"\beta\le\alpha(1/2-\alpha)/2",
        "Las cinco parejas no adyacentes del C5 pesan en total dos. La cota de independencia del artículo da 1/50; a igualdad todas las parejas pesan 2/5 y la recurrencia en el ciclo da pesos 1/5."),
    "B14":("BASE",119,125,"KG(5,2)","rigidity",r"\beta\le\alpha(1/2-\alpha)/2",r"\beta\le\alpha(1/2-\alpha)/2",
        "Cada vértice del Petersen pertenece a dos de las cinco estrellas independientes de KG(5,2), por lo que la independencia es al menos 2/5. La cota de independencia y el recíproco de igualdad dan la cota a todo peso y el valor uniforme."),
    "R01":("R1",85,98,"273/5875","main","cut flips and the budget","los intercambios del corte y el presupuesto","Exclusión de la primera banda de altura en cada corte mínimo orientado con las marcas de la raíz."),
    "R02":("R2",20,42,"19211462299/250000000000","main","eleven $x$-bands","once bandas de $x$","Exclusión de la segunda banda tras la factorización de dos triples en el mismo grafo. Los localizadores que exigen h≤K sólo se aplican en esa banda."),
}
def weighted_foundations():
    d=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    out={}
    for key,(identifier,a,b,marker,article,en,es,note) in FUND.items():
        c=d["checkpoint/"+key]
        r=next(x for x in c["listed_sources"] if x["id"]==identifier)
        src="\n".join(l for j,l in archived(r["lote"],r["ruta"],r["sha256"],r["bytes"]) if a<=j<=b)
        assert marker.casefold() in src.casefold(),key
        loc={}
        for lang,needle in (("en",en),("es",es)):
            base=OUT/("main_paper" if article=="main" else "companions/companion_02_rigidity")
            p=base/lang/f"{article}_{lang}.tex"
            hits=[(i,x) for i,x in enumerate(p.read_text("utf8").splitlines(),1) if needle in x]
            assert hits,(key,lang)
            n,x=hits[0]
            loc[lang]=dict(file=p.relative_to(OUT).as_posix(),line=n,paragraph_sha256=sha256(x.encode()).hexdigest())
        f=c["statement_fields"]
        out[key]=dict(disposition="alcance estructural localizado en el artículo",article=article,primary_bilingual_paragraph=loc,
            primary_member=r["ruta"],primary_sha256=r["sha256"],primary_archive=r["lote"],primary_line_range=[a,b],
            primary_excerpt=src,primary_excerpt_sha256=sha256(src.encode()).hexdigest(),historical_hypotheses=f["hipotesis"],
            historical_conclusion=f["consecuencia"],historical_limitations=f["limitaciones"],location_note=note,new_proof_validation=False)
    return out
