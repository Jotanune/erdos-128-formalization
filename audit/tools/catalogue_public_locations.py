"""Public occurrences with the scientific guard, frozen proof, and literal Lean receipts."""
from pathlib import Path
import json
from hashlib import sha256
from census import OUT
from catalogue_review_records import INDEX, reference

INERTIA=Path("companions/companion_03_inertia_structure")
# The label is the nearest numbered theorem in the public trace. Some results
# are in its preceding paragraph or are externally certified inputs to it.
LOCATIONS={
    "CP3REF-EST-01":("main","l:continuity","HalfStability","beta_lipschitz",
        "ffdc9d22a4f80da5bfd6d417eeb4f61a99777600f863ffd4e1caf6fe7cbe83d7",
        ("On the closed capacity simplex","sobre el símplex cerrado de capacidades"),
        "Lema 2.1 para el símplex cerrado y la norma uno. La reducción a un sitio parcial vale para toda cuota factible en Main_QuotaExtreme.quota_extreme. La constante 1/2 de la prueba histórica anterior es consecuencia inmediata de 1/4."),
    "CP3REF-EXT-BCL-2021":("main","l:continuity","Main_DensityBoundary","density_cut_bounds",
        "ade5dd285af7a9226f4cc913e94f80808558398eab8d524762208327c2ef0985",
        ("Rounding the fibres in turn proves the weighted form","El mínimo de corte, mínimo de un número finito de funciones continuas"),
        "El párrafo posterior al lema da ambos extremos inclusivos por perturbación de pesos y redondeo en las fibras. El teorema ordinario 2(a,b,c) con densidad binomial y orden suficientemente grande es la entrada publicada."),
    "CP3REF-EST-08":("inertia","i:balance","Inertia_BalancedOptima","balanced_optima",
        "f80baebcbb0f1eeb4a61b09918b7f1bf024db6eb3509ef6c987b07ebc54f95c7",
        ("At the same local maximum one can also select a law","En ese mismo máximo se pueden escoger"),
        "El Teorema 5.1 y los párrafos de su prueba establecen simultáneamente los precios, la relación con la holgura media, el campo medio y la cota lineal para todo q. La cota del grado máximo ordinario se obtiene con q uniforme; la ley con holgura positiva requiere su propia selección."),
    "MONEST-INERCIA-C07":("inertia","i:inertia","Inertia_Theorem","physical_bound",
        "7832e2674d6cfb06fbc28f40c4617e9d36bb694ce9034ec27898089e81be2220",
        ("If $n_-(A)\\le3$, then", "$n_-(A)\\le3$"),
        "Cota para todas las capacidades y todo grafo finito sin triángulos de índice negativo ordinario como máximo tres. La entrada finita tipada es el teorema sobre soportes de hasta once sitios."),
    "MONEST-BALANCE":("inertia","i:balance","Inertia_Balance","balance",
        "f80baebcbb0f1eeb4a61b09918b7f1bf024db6eb3509ef6c987b07ebc54f95c7",
        ("At an interior local maximum", "máximo local interior"),
        "Desigualdad para toda dirección de probabilidad en un máximo local interior y consecuencia para el grado máximo al maximizar en un soporte mínimo."),
    "MONEST-C05-ORILLAS":("inertia","i:path","Inertia_PairedShore","remaining_contains_path",
        "3df272dab2f419ebfdb725ce22c1b1858660616b7813fa1c9877d2f85d6d0fbc",
        ("partitioned into pairs of independent shores", "dividido en pares de orillas independientes"),
        "El párrafo anterior al corolario enuncia la cota para pares de orillas arbitrarias con sus guardas. Las 672 hojas son el certificado externo. PairedBound es su entrada en la deducción del camino inducido."),
    "MONEST-IDENTIFICACION":("inertia","i:width","Inertia_Minimum","three_edge_path",
        "26e4195d2c5b0537703e62505a0e604bf8b11f0b3b0926f44aa667494529c501",
        ("endpoints of a simple three-edge path", "extremos de un camino simple de tres aristas"),
        "La identificación de noadyacentes y el levantamiento homomorfo dan el camino en el soporte original de orden mínimo."),
    "MONEST-P11":("inertia","i:inertia","Inertia_Width","SmallHostBound",
        "4ec93aa2424ed33596c27965565a18ccb22b5cb35e15fee51af94bf24cea88bd",
        ("at most eleven vertices satisfies", "hasta once vértices satisface"),
        "La sección sobre modelos finitos enuncia la cota a todo peso y describe sus cinco cubiertas terminales. En Lean se utiliza como entrada finita tipada."),
    "MONEST-SUBCUBICO":("inertia","i:width","Inertia_Minimum","three_edge_path",
        "cb571fd1e065304114813189dcc194e86e0163a6e6a1384717c1eca8c8fd556f",
        ("this condition forces at most twelve sites", "camino simple de tres aristas"),
        "Con grado máximo ordinario tres y condición de caminos, la sección sobre separadores da a lo sumo doce sitios. La clasificación en el extremo de doce y el árbol del modelo son entradas finitas."),
    "MONEST-SIN-C4":("inertia","i:width","Inertia_Pentagon","square_gap",
        "e64a0ade9c697b90a1049ea98d899b9c4d0c09c8036c4d5b2a8456e1d639c009",
        ("the no-square alternative is excluded", "queda excluida la ausencia de cuadrados"),
        "En la sección sobre separadores se impone maximalidad al soporte original mínimo y se excluye que carezca de cuadrados. El módulo indicado comprueba la parte aritmética."),
    "MONEST-CUADRADOS":("inertia","i:width","Inertia_Pentagon","square_gap",
        "61beef6c42dad07e67f74f1f042d198c0f6f59c2e382c9a245b3d0e00b5a9e13",
        ("if distinct squares are pairwise vertex-disjoint", "si los cuadrados distintos son disjuntos"),
        "Se explicitan maximalidad, ausencia de triángulos y grado mínimo al menos tres. La reducción a los dos cuadrados perfectos es sólo el paso aritmético en el módulo indicado."),
    "MONEST-ANCHURA":("inertia","i:width","Inertia_Width","treewidth_five",
        "10119c967fb98c806d78e5aef71cfde316670aef2a082aadf1b659a2559ea566",
        ("has treewidth at least five", "su anchura arbórea es al menos cinco"),
        "La proposición se refiere al soporte original maximal y de orden mínimo. Los separadores de cuatro sitios y la cota de soportes pequeños se tipan por separado."),
}

def locations():
    catalogue={r["id"]:r for r in json.loads(INDEX.read_bytes())["records"]}
    rows={}
    for key,(doc,tag,module,decl,pin,words,scope) in LOCATIONS.items():
        rec=catalogue[key]
        refs=[r for f in rec["fuentes"] if f.get("sha256")==pin and (r:=reference(f))]
        assert refs, key
        hits={}
        for lang,target in zip(("en","es"),words):
            base = Path("main_paper") if doc=="main" else INERTIA
            rel = base/lang/f"{doc}_{lang}.tex"
            lines=(OUT/rel).read_text(encoding="utf-8").splitlines()
            matches=[(i,s) for i,s in enumerate(lines,1) if target in s]
            assert matches,(key,lang,target)
            i,paragraph=matches[0]
            hits[lang]={"file":rel.as_posix(),"line":i,"paragraph_sha256":sha256(paragraph.encode()).hexdigest()}
        receipt=OUT/"lean_suite/receipts"/(module+".json")
        d=json.loads(receipt.read_bytes())
        lean=OUT/"lean_suite"/(module+".lean")
        assert sha256(lean.read_bytes()).hexdigest()==d["source"]
        if decl=="SmallHostBound":
            assert "def SmallHostBound : Prop" in lean.read_text(encoding="utf-8")
        else:
            assert "."+decl+"'" in d["output"],(key,decl)
        rows[key]=((doc,tag,module,scope),dict(primary_document=refs[0]["path"],primary_sha256=pin,
            primary_proof_sources=refs, bilingual_paragraph=hits, lean_locator=decl))
    return rows

if __name__=="__main__":
    print(len(locations()))
