"""Reconcile numbered external results with archived original articles.

Printed page numbers and PDF indices are kept separate. Imported proofs,
counterexamples to an intermediate step, and strengthened variants are not
identified with the published theorem solely because they refer to its page.
"""
from io import BytesIO
from hashlib import sha256
import re
from zipfile import ZipFile
from pypdf import PdfReader
from catalogue_primary_index import CHECKPOINT
import json

PAPERS = {
    "RT": ("lote-0037.zip","exchange_r31_lpr_2002_01498v2_source.pdf",
           "69a230c7c5fa48c7faa18b4fda29f322d006f5ab95fbee0413c87921850de4c3",0),
    "RZ": ("lote-0037.zip","exchange_r32_razborov_2104_09406v2_source.pdf",
           "c9ffc6b1eca473bbe2b405488b60d03369d0160d9fd25533a5dc17616d28d734",0),
    "BC": ("lote-0037.zip","external_cut_sources_r220/bcl_2103_14179v1.pdf",
           "ade5dd285af7a9226f4cc913e94f80808558398eab8d524762208327c2ef0985",0),
    "MS": ("lote-0024.zip","auxiliary_20261027_r3_C5_free_homomorphism/Messuti_Schacht_odd_girth_primary.pdf",
           "06578a910cec1705854c113a20bfb13026c503b5208368ee3c0f5d85d88950d3",0),
    "LZS": ("lote-0037.zip","external_letzter_snyder_primary_20261028/Letzter_Snyder_1610_04932v3.pdf",
            "95ad9cd54d5de91c7b32355333c781663fd963dd6444819ceda6bf1a9f73f589",0),
    "KS": ("lote-0012.zip","_global_pairing_quota_three_fifths_payment_D7_20261106/sources/keevash_sudakov_2003_localdensity.pdf",
           "0e56009fc10013b7e8a6ce545de4de9e0f7bd7f2bd2399a9b9b6191079243b2d",138),
    "NY": ("lote-0036.zip","exchange_r138_norin_yepremyan_1311_5818v2_source.pdf",
           "3ba6d0f2bad685bcb779493623eaaf9ce716ee0926d1c6c20bb09c8f4a7c6d25",0),
}
# (pdf index starting at 1, label). Where a part of a proposition is intended
# the letter is kept in the note too; pages below are its statement pages.
LZS={k:(p,f"Claim {int(k)}") for k,p in (
    ("12",8),("13",10),("14",11),("16",12),("17",13),("19",14),("20",15),
    ("21",15),("22",16),("23",17),("24",17),("25",18),("26",19),("27",19),
    ("30",23),("31",24),("34",26))}
LZS.update({
    "01":(6,"Proposition 10"),"04":(5,"Theorem 4"),"05":(5,"Lemma 5"),
    "06":(5,"Lemma 6"),"07":(5,"Corollary 7"),"08":(6,"Lemma 8"),
    "11":(7,"Observation 11"),"15":(12,"Proposition 15"),"18":(14,"Proposition 18"),
    "28A":(20,"Proposition 28"),"28C":(20,"Proposition 28"),"28D":(20,"Proposition 28"),
    "29":(22,"Theorem 29"),"32":(25,"Corollary 32"),"33":(26,"Lemma 33"),
})
KS={"01":[(2,"Theorem 1.1")],"03":[(4,"Lemma 2.2"),(7,"Lemma 3.1")],
    "04":[(8,"Proposition 3.2")],"05":[(5,"Lemma 2.3"),(8,"Lemma 3.3")],
    "06":[(5,"Corollary 2.4"),(8,"Corollary 3.4")],"07":[(4,"Theorem 2.1")],
    "09":[(3,"Theorem 1.2"),(3,"Corollary 1.3")],"10":[(12,"Lemma 4.1")],
    "11":[(3,"Theorem 1.4"),(3,"Corollary 1.5")],"16":[(12,"Lemma 4.1"),(13,"Lemma 4.2")],
    "18":[(2,"Theorem 1.1")]}
NY={"01":(4,"Lemma 2.2"),"03":(5,"Theorem 2.4"),"04":(5,"Theorem 2.5"),"05":(5,"Corollary 2.6"),
    "11":(6,"Theorem 3.1"),"14":(11,"Lemma 4.5"),"15":(11,"Theorem 4.7"),"17":(12,"Theorem 5.1"),
    "18":(13,"Lemma 5.3"),"19":(13,"Lemma 5.4")}
SOURCES={"LZS":{k:[v] for k,v in LZS.items()},"KS":KS,"NY":{k:[v] for k,v in NY.items()}}
# The Ramsey--Turán article bounds total edges, for ordinary finite blow-ups.
# The unsigned spectral and weighted transfers of other cards are separate.
SOURCES.update({
    "RT":{
        "01":[(5,"Fact 2.1"), (5,"Lemma 2.2")], "02":[(6,"Lemma 2.3")],
        "03":[(6,"Corollary 2.4")], "04":[(8,"Fact 3.1")],
        "05":[(9,"Fact 3.2"), (9,"Lemma 3.3")], "07":[(14,"Fact 4.2")],
        "08":[(15,"Fact 4.5")], "09":[(18,"Fact 4.6")],
        "10":[(12,"Lemma 4.1")], "11":[(20,"Claim 4.7")],
        "12":[(15,"Lemma 4.4")], "13":[(3,"Theorem 1.3"), (22,"Fact 5.2")],
        "14":[(3,"Theorem 1.2"), (24,"Corollary 5.3")],
    },
    "RZ":{"01":[(6,"Theorem 3.1"),(8,"(3)")],"02":[(8,"(4)")],
          "03":[(7,"Theorem 3.3")],"04":[(10,"Lemma 4.1")],
          "06":[(7,"Theorem 3.4")],"07":[(7,"Theorem 3.5")],"09":[(7,"Theorem 3.8")]}, "BC":{"03":[(2,"Theorem 2")]},
    "MS":{"03":[(3,"Lemma 2.1")], "05":[(6,"Lemma 2.3")], "06":[(11,"Claim 3.1"),(11,"Claim 3.2")]},
})

# Verified scopes for further printed auxiliary estimates. Reductions involving
# extra hypotheses, missing labels in a model, or a corrected map stay separate.
MORE={
    "NY09":([(8,"Lemma 3.3")],"Ocho masas cíclicas de suma uno y piso 1/14, con cada triple de masa al menos 5/14. El cálculo sólo afirma el polinomio de la ventana seleccionada."),
    "NY10":([(8,"Lemma 3.4")],"Once masas de suma uno y piso 1/14; las cuatro posiciones de cada ventana deben pesar al menos 5/14. La estimación se refiere al polinomio de las dos posiciones extremas."),
    "NY12":([(2,"Theorem 1.1")],"El teorema ordinario exige grado mínimo 5n/14. Para el enunciado ponderado, en un soporte fijo los pesos con Aw≥5/14 forman un politopo racional; se aproximan en esa misma cara por pesos racionales. En los blow-ups de orden común par todas las fibras conservan la guarda y la continuidad da el extremo cerrado."),
    "NY20":([(13,"Theorem 5.2")],"Tricotomía de densidad y estructura del grafo ordinario con al menos (1/5−δ)n² aristas. Cada alternativa conserva los parámetros del teorema impreso."),
    "NY22":([(2,"Theorem 1.2")],"El intervalo de densidad es existencial. El resultado ordinario se aplica a los blow-ups en su interior; para los grafos ponderados puede escogerse un intervalo cerrado más estrecho manteniendo la misma afirmación existencial."),
    "NY23":([(19,"Theorem 6.3")],"Teorema ordinario de estabilidad del Petersen bajo la definición de δ-aproximación del artículo. La proximidad pertinente requiere una partición con masas y ediciones controladas."),
    "MS07":([(2,"Theorem 1.2")],"Hipótesis simultáneas de cintura impar al menos 2k+1 y piso estricto 3n/(4k), k≥2. Una aproximación racional en el soporte positivo mantiene ese piso. El homomorfismo del blow-up se restringe a un representante de cada fibra; promediar las rotaciones de un independiente de k sitios da la cota de masa."),
    "BC05":([(5,"Theorem 4")],"La eliminación con grado a lo sumo 3j/8 restaura cada sitio en el lado de menor coste, por lo que suma como máximo la mitad del grado. Sumar de m+1 a n da el término 3(n²−m²+n−m)/32. La cola de densidad del teorema impreso es asintótica en el orden."),
    "BC06":([(2,"Theorem 3")],"La versión de Erdős, Győri y Simonovits citada aquí por BCL conserva la desigualdad entre defectos de bipartización con al menos n²/5 aristas. La formulación abreviada en esa página sólo da la comparación de D₂; fortalecerla exige su fuente original."),
}
for _key,(_positions,_scope) in MORE.items():
    SOURCES[_key[:2]][_key[2:]]=_positions

CASES={"28A":"apartados (a) y (b)","28C":"apartado (c)","28D":"apartado (d)"}

def printed_sources(inventory):
    cards={r["id"]:r for r in json.loads(CHECKPOINT.read_bytes())}
    result={}
    for prefix,(lot,member,expected,offset) in PAPERS.items():
        with ZipFile(inventory/"copias"/lot) as archive:
            pdf=archive.read(member)
        assert sha256(pdf).hexdigest()==expected
        pages=PdfReader(BytesIO(pdf)).pages
        used={i for row in SOURCES[prefix].values() for i,m in row}
        content={i:pages[i-1].extract_text() or "" for i in used}
        for suffix,anchors in SOURCES[prefix].items():
            key=prefix+suffix
            card=cards[key]
            assert any(a["ruta"]==member and a["lote"]==lot and a["sha256"]==expected for a in card["fuentes"])
            passages=[]
            for number,marker in anchors:
                if re.fullmatch(r"\(\d+\)",marker):
                    match=re.search(re.escape(marker)+r"(?=\s|$)",content[number])
                elif prefix=="RZ":
                    match=re.search(r"(?m)^[ \t]*"+re.escape(marker)+r"(?=\s|\.|$)[^\n]*",content[number])
                else:
                    match=re.search(r"(?m)^[ \t]*"+re.escape(marker)+r"(?=\.|\s*\(|\s+[A-Za-z])[^\n]*",content[number])
                assert match,(key,number,marker)
                start=match.start()
                snippet=content[number][start:start+320]
                passages.append(dict(pdf_page=number,printed_page=number+offset,marker=marker,
                    opening_sha256=sha256(snippet.encode()).hexdigest()))
            scope=card["argumento_o_localizador"]
            if prefix=="RZ" and suffix in {"01","02","03","04","06","07"}:
                qualification={
                    "01":"La fórmula (3) y el caso de igualdad de Clebsch son los del original. La lectura ponderada utiliza muestreo iid y continuidad de las densidades inducidas.",
                    "02":"La fórmula (4) de la prueba conserva el término de emparejamientos inducidos; el apartado (b) destacado en el teorema recoge el caso sin ellos. Las densidades se extienden a pesos reales por continuidad.",
                    "03":"El teorema impreso se refiere al soporte ordinario sin dos aristas inducidas disjuntas. Un 2K2 inducido en un blow-up independiente necesita cuatro fibras distintas, pues no contiene gemelos falsos. Esto conserva la guarda en la transferencia.",
                    "04":"El lema impreso enuncia la desigualdad con el grado máximo. El cálculo de la ficha usa la vecindad máxima y su complemento, ponderados por sus masas, y especializa el grado a D≥1/4.",
                    "06":"Se cita la desigualdad ordinaria en la banda cerrada del original. Para extenderla al borde con pesos reales puede añadirse masa aislada que tienda a cero antes de aproximar por blow-ups racionales en el interior; la continuidad da la desigualdad débil.",
                    "07":"El teorema impreso trata grafos ordinarios fuertemente regulares. La extensión consignada conserva la misma masa total de cada fibra del cociente.",
                }
                scope=qualification[suffix]+" "+scope
            if key in MORE:
                scope=MORE[key][1]+" "+scope
            if prefix=="LZS" and suffix in CASES:
                scope=CASES[suffix]+". "+scope
            result[key]=dict(disposition="referencia externa cotejada",primary_member=member,primary_sha256=expected,
                primary_page=passages[0]["printed_page"],primary_marker=anchors[0][1],paper_passages=passages,
                historical_domain=card["objeto_y_dominio"], historical_hypotheses=card["hipotesis"],historical_statement=card["conclusion"],location_note=scope)
    return result

if __name__=="__main__":
    print(len(printed_sources(CHECKPOINT.parents[1]/"01_INVENTARIO")))
