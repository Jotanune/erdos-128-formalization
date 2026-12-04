"""Locate the numbered statements and regional fractions in the distributed PDFs."""
import re
import unicodedata
from pypdf import PdfReader
from assemble import DOCS
from census import OUT, read, sha, dump

ENV = {"theorem": ("Theorem", "Teorema"), "prop": ("Proposition", "Proposición"),
       "lemma": ("Lemma", "Lema"), "cor": ("Corollary", "Corolario")}
NAMES = {"main": "Principal", "cayley": "Cayley", "rigidity": "Rigidez", "inertia": "Inercia"}
NUMBERS = {"Cuatro referencias en Higman–Sims":"1319/61250","Bosque universal":"49/2000", "Frontera":"489/20000",
           "Ventana de compras sobre la orilla":"23/1000",
           "Límite de densidad de la ventana general":"13/50",
           "Límite para un corte de coste interno a lo sumo 1/25":"7/25",
           "Extremo del presupuesto afín de corte":"18693/800000",
           "Cota con núcleo conexo y tope de grado":"122031/5000000",
           "Núcleo conexo con pérdida reducida":"3999/200000",
           "Cota con dos componentes y tope de grado":"2443/100000",
           "Exclusión sin tope de grado":"152779/6250000", "Orilla derecha":"488999/20000000",
           "Cola de densidad":"48899/2000000", "Frontera oblicua":"488899/20000000",
           "Transferencia publicada":"15/188", "Transferencia con la hipótesis del preprint":"7/100",
           "Cierre del control que faltaba":"8639/364500", "Momento cúbico":"464617/20000000",
           "Techo bipartito centrado":"844561/12500000", "Fallo de la dicotomía reparada":"4306971/164738000"}

def clean(text):
    text = re.sub(r"(?<=[^\W\d_])-\s*\n\s*(?=[^\W\d_])", "", text)
    text = unicodedata.normalize("NFKD", text).replace("ı","i")
    return re.sub(r"\s+", "", "".join(c for c in text if not unicodedata.combining(c) and c not in "´\u00ad")).lower()

def locate():
    rows, fractions, hashes, balance_pages, forest_pages = {}, {}, {}, {}, {}
    main_text = {}
    for doc, rel in DOCS.items():
        rows[doc] = {}
        for idx, lang in enumerate(("en", "es")):
            job = f"{doc}_{lang}"
            folder = OUT / rel / lang
            pdf = folder / (job+".pdf")
            raw_pages = [p.extract_text() or "" for p in PdfReader(pdf).pages]
            pages = [clean(t) for t in raw_pages]
            hashes[job] = sha(pdf)
            tex = (folder/(job+".tex")).read_text(encoding="utf-8")
            aux = (folder/(job+".aux")).read_text(encoding="utf-8")
            labels = {key: (n,int(p)) for key,n,p in re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}",aux)}
            for env, key in re.findall(r"\\begin\{(theorem|prop|lemma|cor)\}\\label\{([^}]+)\}",tex):
                n,page = labels[key]
                name = ENV[env][idx]
                heading = clean(name+n+".")
                if heading not in pages[page-1]:
                    printed = [i for i in range(max(1,page-1),min(len(pages),page+1)+1) if heading in pages[i-1]]
                    assert len(printed)==1,(job,key,page,name,printed)
                    page = printed[0]
                rows[doc].setdefault(ENV[env][1]+" "+n,{})[lang] = page
            if doc == "inertia":
                terms = ("Carathéodory", "common expected slack" if lang=="en" else "holgura esperada", "a smallest cover" if lang=="en" else "una cubierta mínima",
                         "upper endpoint" if lang=="en" else "umbral superior",
                         "occupied neighbours" if lang=="en" else "vecinos ocupados",
                         "interaction graph" if lang=="en" else "costes cruzados")
                balance_pages[lang] = {t:[i for i,page in enumerate(pages,1) if clean(t) in page] for t in terms}
                assert all(balance_pages[lang].values()), (job,balance_pages[lang])
            if doc == "main":
                key_terms={"en":("least possible energy","normalized residual graph","Eriksson"),
                           "es":("energía mínima se denota","residual normalizado","Eriksson")}[lang]
                main_text[lang]={t:[i for i,page in enumerate(pages,1) if clean(t) in page] for t in key_terms}
                assert 1 in main_text[lang][key_terms[0]], (job,key_terms[0])
                shore_page=labels["t:shore"][1]
                assert shore_page in main_text[lang][key_terms[1]], (job,shore_page)
                assert len(main_text[lang]["Eriksson"])>=2, job
                forest_pages[lang]={}
                for digits in (str(read(OUT/"build/forest-joint-coverage.json")["total_distinct"]),str(read(OUT/"build/forest-joint-scan.json")["inspected"]),str(read(OUT/"build/forest-joint-scan.json")["passed"]),str(read(OUT/"build/colored-scalar-records.json")["active"]),"13130","2426404","18897","16632","574409"):
                    mark=re.compile(r"(?<![0-9])"+r"[,.\s]*".join(digits)+r"(?![0-9])")
                    matched=[i for i,page in enumerate(raw_pages,1) if mark.search(page)]
                    assert matched,(job,digits)
                    forest_pages[lang][digits]=matched
                for desc,value in NUMBERS.items():
                    numerator, denominator = value.split("/")
                    literal = re.compile(r"(?<!\d)" + numerator + r"\s*/\s*" + denominator + r"(?!\d)")
                    compact = re.compile(r"(?<!\d)" + re.escape(value) + r"(?!\d)")
                    pages_with = [i for i,(raw,t) in enumerate(zip(raw_pages,pages),1) if literal.search(raw) or compact.search(t)]
                    assert pages_with,(job,value)
                    fractions.setdefault(desc,{})[lang] = pages_with
    assert all(set(r)=={"en","es"} for d in rows.values() for r in d.values())
    return {"pdf_sha256":hashes,"statements":rows,"fractions":fractions,"definitions_recombination_literature":main_text,"balanced_law":balance_pages,"direct_forest_counts":forest_pages}

def render(x):
    md = OUT / "AUDITORIA_COBERTURA_PDF_LEAN.md"
    forest = read(OUT/"build/forest-inherited-geometry.json")
    linked = forest["archived_count"] + forest["additional_count"]
    extra = read(OUT/"build/forest-extra-pure.json")
    assert linked==extra["previously_linked"]
    linked += extra["additional"]
    groups=[read(p) for p in (OUT/"build/forest-direct-batches").glob("*.json")]
    assert len(groups)==137 and sum(g["accepted"] for g in groups)==18897
    linked += sum(g["accepted"] for g in groups)
    split=[read(p) for p in (OUT/"build/forest-direct-subdivision").glob("*.json")]
    assert len(split)==89 and sum(len(r["rows"]) for r in split)==13130
    linked += sum(len(r["rows"]) for r in split)
    recent=read(OUT/"build/forest-joint-coverage.json")
    assert linked<=recent["total_distinct"]<=99075
    count_text = format(recent["total_distinct"],",").replace(",",".")
    if (OUT/"build/forest-universal-instance.json").is_file():
        universal=read(OUT/"build/forest-universal-instance.json")
        assert universal["covered_upper"]==98886 and universal["covered_lower"]==189
        roots="La prueba sobre el símplex cerrado aplica el certificado a las dos raíces y se reprodujo desde fuente. "
    elif recent["total_distinct"]==99075:
        roots="Todas las hojas tienen un cierre físico verificado. La instancia conjunta del teorema sobre el símplex cerrado sigue en curso. "
    else:
        roots="Las restantes conservan obligaciones en ambos umbrales. "
    keep = (f"En el bosque a 49/2000, las comparaciones de cajas y su cotejo con las hojas originales enlazan {count_text} de las 99.075 hojas con el argumento físico en Lean. Las mismas hojas se comprueban en todo el intervalo de 49/2000−2⁻⁴⁰ a 49/2000. " + roots +
            "Las 44 elecciones de los cuatro recorridos codiciosos y el valor esperado de la martingala de 16.384 hojas tienen una interpretación física formal. Se demuestra el coste de la política corregida y el mínimo de cada política híbrida en los dos ejemplos conexos. Para la arista aislada se verifican la unicidad del modo, la saturación simultánea y los costes de los 24 recorridos para los dos signos y las seis ponderaciones. En orden seis se comprueban las 278.370 entradas de productos geométricos localizados y se formaliza su media física. También se demuestran en Lean las 24 filas de la marca independiente. Están comprobadas las dos filas cúbicas, las doce compras ancladas y las marginales de cuatro y cinco sitios. La especialización a cada dual y a sus cajas originales se documenta en el [registro de ensamblaje](build/colored-assembly-status.md) y en el manifiesto formal. "
            "En rigidez se demuestran la clasificación medible de igualdad en dos quintos y su ventana, la construcción del cociente por defectos nulos y la ventana correspondiente con sus entradas publicadas. Con las dos clasificaciones ordinarias, la cota 23/1152 alcanza todo grafo finito de pesos positivos y grado e independencia un tercio, los grafones escalonados finitos y las cubiertas de excedente positivo. La reparación de las muestras y la compacidad dan 23/1152 para todo grafón admisible de grado e independencia un tercio y una ventana estricta de umbral 1151/57600. "
            "En inercia se construyen físicamente las mitades para el pegado de piezas de Petersen a partir de las desigualdades enteras del censo de 5.962 paneles. [Pruebas y obligaciones por artículo](lean_suite/COBERTURA.md).")
    count = sum(len(d) for d in x["statements"].values())
    reconciliation = read(OUT/"build/catalogue-reconciliation.json")
    copies = format(reconciliation["exact_catalogue_copies"],",").replace(",",".")
    distinct = format(reconciliation["entries_after_identical_copies"],",").replace(",",".")
    text = ["# Cobertura documental y formal de la suite arXiv v2", "",
            f"El cotejo localiza los {count} enunciados numerados de cada idioma directamente en las páginas impresas. El corte comprende la tercera ronda de cajas y la cuarta ronda espectral. [Huellas y localización de cada resultado](build/pdf-coverage.json).",
            "", "## Alcance del contenido", "",
            f"Las 1.274 filas del primer catálogo y las 2.045 de la monografía tienen una disposición individual. La comparación literal de enunciado, ámbito, hipótesis, argumento, dependencias, límites y recepción identifica {copies} copias, que dejan {distinct} fichas distintas. Para cada ficha se ha vuelto a leer al menos una fuente citada y para cada remisión pública se cotejaron ambos originales. El [recibo reproducible](build/catalogue-acceptance.json) identifica también la referencia pública o la reserva individual de cada uno de los 83 ciclos. El [registro por ficha](build/catalogue-reconciliation.json) conserva las restricciones, los experimentos y las obligaciones consignadas en origen.",
            "", "Las cotas regionales se encuentran en el §3.2 del principal en ambos idiomas. Las fracciones precisas y las hipótesis de las dos guardas se cotejan también sobre los originales. [Núcleo conexo](../nexus_bound/cycles/b23/audit_b23.md) · [Dos componentes](../nexus_bound/cycles/b24/audit_b24.md).",
            "", "## Alcance de Lean", "",keep,"", "## Resultados localizados en los PDF entregados","",
            "| Artículo | Enunciado | Página EN | Página ES |","|---|---|---:|---:|"]
    for doc, entries in x["statements"].items():
        for label, page in entries.items():
            cells = [f"[{page[l]}]({DOCS[doc]}/{l}/{doc}_{l}.pdf#page={page[l]})" for l in ("en","es")]
            text.append("| "+" | ".join([NAMES[doc],label,*cells])+" |")
    text += ["","## Cotejos adicionales en el artículo principal","",
             "| Resultado | Fracción | Páginas EN | Páginas ES |","|---|---|---|---|"]
    for desc,page in x["fractions"].items():
        text.append("| "+" | ".join([desc,NUMBERS[desc],*(", ".join(map(str,page[l])) for l in ("en","es"))])+" |")
    text += ["","[Informe](SUITE_V2_FINAL_REPORT.md) · [Matriz de obligaciones matemáticas](lean_suite/COBERTURA.md) · [Trazabilidad](INTERNAL_TRACEABILITY.md)"]
    md.write_text("\n".join(text)+"\n",encoding="utf-8")

if __name__ == "__main__":
    data = locate()
    dump(OUT/"build/pdf-coverage.json",data)
    render(data)

