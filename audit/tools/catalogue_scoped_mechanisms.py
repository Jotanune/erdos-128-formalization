"""Read the individual source rows and attached objects for fifteen historical families."""
from fractions import Fraction
import json
from catalogue_parent_proofs import OUT,object_record,primary_rows,sha
from catalogue_primary_index import canonical_hash

# Identifiers are frozen here so a new or superseded card cannot silently enter the edition.
SCOPE={
 "BM":("ventanas circulares bajo el mapa homomorfo original","01 02 03 04 05 06 07"),
 "BP":("cuotas, indicadores de fibras y condiciones de las fuentes de Bispo","01 02 03 04 05 06 07"),
 "ED":("edición de pentágonos, restauración y retorno al soporte","01 02 03 04 05 06 09 10 12 13 14 15 16"),
 "LT":("normalización, implicaciones y certificados de la literatura anterior","02 03 04 05 06 07 08 09 10 11 12"),
 "CD":("perfiles puros y mixtos medidos en los dos lados de un mismo corte","03 04 05 06 07 08 09 10 11 12"),
 "VD":("variación de grados y presupuestos de codegrados en el modelo especificado","01 02 03 05 06 07 08 09 10 11"),
 "UQ":("momentos uniformes, conductancia y calibración de una sola realización","01 02 03 04 05 06 07"),
 "KC":("recursos simultáneos de las dos orientaciones del núcleo bipartito","01 07 08 09 11 12 16 20 21 23 24 26"),
 "AM":("momentos adaptativos, pendientes y regímenes de igualdad","01 02 03 04 05 06 07 08 09 10"),
 "MR":("exceso físico y restricciones necesarias en un soporte mínimo","01 02 03 04 05 06 07 08 09 10"),
 "GRP":("costes de las recetas y guardas por sector en Grötzsch","01 02 03 04 05 06 07 08 09 10"),
 "SP":("borrado de separadores, conservación de masa y precio de las interfaces","01 02 03 04 06 07 09 10 11 12"),
 "MY":("cubiertas equilibradas y levantamientos en la familia de Mycielski","01 02 03 04 05 06 07 08"),
 "ZE":("formas espectrales, recorte y restauración en la caja equilibrada","01 02 06 07 08 09 12 14 15 16 17"),
 "BR":("presupuestos de signo y cotas de los operadores en las baldosas históricas","01 04 05 06 07 08 11 12"),
}
KEYS={prefix+num:family for prefix,(family,nums) in SCOPE.items() for num in nums.split()}
assert len(KEYS)==144
# A consequence of the final bound is not a replay of a historical proof.
WEAKER={"CD05":"1/40","CD06":"499/20000","CD07":"623/25000","AM02":"501/20000"}
# These are distinct from the generally applicable, private auxiliary arguments.
SPECIAL={
 "BP02":"conjetura histórica sobre todas las cuotas",
 "BP04":"anuncio sin la construcción física requerida",
 "LT03":"cota externa de cuatro ciclos con certificado no reproducido en esta suite",
 "LT05":"implicación condicionada al mayorante de cuatro ciclos",
 "LT07":"atribución bibliográfica pública; la tangencia en densidad alta es una dependencia del argumento original",
 "LT09":"transferencia por integralidad bajo la cota antecedente y las restricciones sobre el orden",
 "LT11":"dual externo de orden diez publicado sin reconstrucción de sus residuos",
 "LT12":"anuncio sobre tamaño de cortes, pendiente de auditar su certificado de banda",
 "AM07":"propuesta archivada de margen uniforme para grafones",
 "AM08":"propuesta de estabilidad con constantes y guardas propias",
 "AM10":"propuestas archivadas de márgenes explícitos para el umbral algebraico",
 "CD11":"propuesta archivada de estrictez en el espacio de grafones",
 "GRP02":"cobertura geométrica de las ventanas; la construcción de perfiles se coteja aparte",
 "GRP08":"legalidad de las columnas; la cota global del coste requiere su combinación",
 "GRP10":"implicación con patrón de signos central",
 "BR07":"composición histórica en su cuota y su versión de la guarda",
 "BR11":"comparación temporal de endpoints abiertos de un cribado",
 "SP03":"ejemplo de separador en un grafo concreto",
 "ZE09":"calibraciones físicas de Petersen y Clebsch",
 "UQ01":"realización finita de diez momentos",
 "UQ02":"testigos físicos en el calibrador original",
 "UQ03":"aplicación de Cauchy a una realización particular",
 "UQ06":"intervalo condicionado a un mismo contraejemplo estricto",
}
BARRIERS={"BM05","BP03","BP07","BR12","CD10","MR08","MR09","VD08","ZE07","ZE08","ZE17"}
def mechanisms():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    primary=primary_rows(cards,KEYS)
    out={}
    for k,family in KEYS.items():
        tab,fields=primary[k]
        card=cards["checkpoint/"+k]
        s=card["statement_fields"]
        assert canonical_hash(s)==card["claim_fields_sha256"] and all(s[f] for f in ("hipotesis","estado","prueba","consecuencia","limitaciones"))
        refs=card["listed_sources"]
        assert [r["id"] for r in refs]==fields[6].split(",")
        def located(ref):
            return dict(id=ref["id"],**object_record(ref["lote"],ref["ruta"],ref["sha256"],ref["bytes"]))
        disposition=("barrera específica o afirmación auxiliar refutada" if k in BARRIERS else
                     SPECIAL.get(k,"resultado auxiliar con alcance y prueba archivados"))
        scope=family+". "+s["consecuencia"]+" "+s["limitaciones"]
        row=dict(disposition=disposition,location_note=scope,source_table=tab,
            original_recorded_status=s["estado"],historical_statement=s["enunciado"],historical_hypotheses=s["hipotesis"],
            historical_domain=s["universo"],historical_proof_locator=s["prueba"],historical_conclusion=s["consecuencia"],
            historical_limitations=s["limitaciones"],historical_dependencies=s["dependencias"],
            historical_sources=[located(r) for r in refs],historical_reviews=s["auditorias"],
            named_review_objects=[located(r) for r in s["auditorias"] if all(f in r for f in ("id","lote","ruta","sha256","bytes"))],
            public_theorem_mapping=False,new_proof_validation=False)
        if k in WEAKER:
            q=WEAKER[k]
            assert q in s["consecuencia"] and Fraction(49,2000)<Fraction(q)
            proof=json.loads((OUT/"build/forest-universal-instance.json").read_bytes())
            assert (proof["covered_lower"],proof["covered_upper"])==(189,98886)
            mod="Main_ForestArchiveEntire"
            rec=json.loads((OUT/"lean_suite/receipts"/(mod+".json")).read_bytes())
            assert proof["object"]==rec["olean"]==sha((OUT/"lean_suite"/(mod+".olean")).read_bytes())
            assert proof["source"]==rec["source"]==sha((OUT/"lean_suite"/(mod+".lean")).read_bytes())
            assert "Historical.Entire.nominal'" in rec["output"]
            for lang in ("en","es"):
                assert (OUT/"main_paper"/lang/("main_"+lang+".tex")).read_text("utf8").count(r"\label{t:forest}")==1
            row.update(disposition="cota histórica deducida de una cota pública más fuerte",
                       article="main",tex_anchor="t:forest",lean_evidence=mod,lean_declaration="Historical.Entire.nominal",
                       public_theorem_mapping=True,exact_margin=str(Fraction(q)-Fraction(49,2000)),
                       location_note=f"La cota universal pública da β < 49/2000 < {q} para todo grafo finito admisible. El estado propio de la demostración histórica y sus hipótesis se conservan en esta fila.")
        out[k]=row
    return out
if __name__=="__main__":
    rows=mechanisms()
    (OUT/"build/catalogue-scoped-mechanisms.json").write_bytes((json.dumps(rows,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(rows),sum(r["public_theorem_mapping"] for r in rows.values()))
