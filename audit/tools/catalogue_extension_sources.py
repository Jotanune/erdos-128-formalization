"""Identify the source passages for the historical existential-extension entries."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile

from pypdf import PdfReader

MEMBER = "main_r4_pattern_host_general_20261028/region2/primary_EvenZohar_Linial_1306_5637.pdf"
DIGEST = "24e02bcf6b336c4ce53fe491873b37d7fa1606b70f9fb3cd5bbb6a41204ef3b5"
# Printed page, searchable passage and scope of each catalogue record.
PASSAGES = {
    "EL01": (3, "Lemma 1.", "Los lemas 1–3 comparan las formas de extensión. Los umbrales de aridad respectivos son 2, 3 y 2."),
    "EL02": (3, "Corollary 4", "El corolario 4 recoge de Cherlin la caracterización para k≥3 con sus tres condiciones, incluidas las excepciones circulares."),
    "EL03": (4, "multiplicity of G", "Definición de multiplicidad y cadena de implicaciones de Cherlin para grafos triplemente completos."),
    "EL04": (4, "Proposition 5.", "La propiedad de fragmentación de la matriz implica la extensión de las ternas en el grafo de Albert."),
    "EL05": (5, "Corollary 6.", "Régimen logarítmico de ambos lados de la matriz; la conclusión de abundancia de grafos se refiere a órdenes pares."),
    "EL06": (5, "Lemma 7.", "Intersección de tres bolas binarias con radios enteros no negativos y las tres desigualdades de distancia."),
    "EL07": (5, "Proposition 9.", "Proposiciones 8–9 sobre el cubo lejano: extensión triple, multiplicidad de pares binomial y de ternas uno. La independencia tiene referencia separada."),
    "EL08": (6, "partition C3k+1", "La partición del cubo da el resultado explícito para m≥4. En la página 7 se anuncia sin demostración la familia interpolada."),
    "EL09": (8, "Corollary 11.", "El corolario 11 exige un torneo fragmentado y m≥2; la proposición 10 demuestra antes la construcción de cuatro clases."),
    "EL10": (9, "Corollary 13.", "La proposición 12 y el corolario 13 dan multiplicidad inferior prescrita para pares independientes en familias arbitrariamente grandes."),
}

def extension_sources(inventory):
    archive = Path(inventory)/"copias/lote-0061.zip"
    with ZipFile(archive) as source:
        payload = source.read(MEMBER)
    assert sha256(payload).hexdigest()==DIGEST
    pages = PdfReader(BytesIO(payload)).pages
    output = {}
    for key,(number,marker,scope) in PASSAGES.items():
        assert marker in pages[number-1].extract_text(),(key,marker)
        output[key] = dict(disposition="referencia externa cotejada", primary_member=MEMBER,
                           primary_sha256=DIGEST, primary_page=number, primary_marker=marker,
                           location_note=scope)
    assert "without proving their properties" in pages[6].extract_text()
    return output
