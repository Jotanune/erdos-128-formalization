"""Private editorial reception of individual auxiliary reductions and failed outer cones."""
from hashlib import sha256
from pathlib import Path
from census import OUT

# A mathematical locator inside the independent terminal report and the editorial
# status. The reference register separately stores its conclusion and proof guards.
REDUCTION = "regla auxiliar condicionada conservada en la traza"
RELAXATION = "diagnóstico de una relajación exterior conservado en la traza"
BARRIER = "barrera de un método o factorización conservada en la traza"
SECTIONS = "resultado de sección fija sin extensión a la caja"
CASES = {
    10: (REDUCTION,"guarda necesaria"), 11: ("reducción existencial licenciada; exclusión del representante pendiente","representante común"),
    15: (REDUCTION,"4339/10000"),19:(RELAXATION,"16 recintos exteriores"),
    20:(RELAXATION,"17 pseudoleyes"),21:(BARRIER,"máximo por paridad"),
    22:(BARRIER,"seudoley puntual"),25:(RELAXATION,"36 perfiles exactos"),
    26:(RELAXATION,"cuatro filas globales"),27:(RELAXATION,"dos seudoleyes racionales"),
    28:(RELAXATION,"igualdades de rango"),30:(RELAXATION,"ocho cajas"),
    31:(RELAXATION,"seudoley racional"),32:(RELAXATION,"31/80"),
    41:(RELAXATION,"condiciones físicas adicionales"),42:(RELAXATION,"53/100"),
    43:(RELAXATION,"conos exteriores"),44:(SECTIONS,"7/250"),
    45:("rayos retirados por una fila de grado físicamente incorrecta","techo físicamente incorrecto"),
    46:(RELAXATION,"dos desigualdades físicas"),47:(RELAXATION,"cinco sitios"),
    48:(RELAXATION,"seudoley racional factible"),49:(RELAXATION,"4339/10000"),
    50:(RELAXATION,"cuña izquierda"),51:(RELAXATION,"comparaciones físicas condicionadas"),
    53:(RELAXATION,"comparación física"),54:(RELAXATION,"seudoley exacta"),
    55:(SECTIONS,"dos anclajes racionales"),57:(BARRIER,"factorización de dos ranuras"),
    58:(RELAXATION,"3r/50"),59:(RELAXATION,"31 direcciones"),60:(RELAXATION,"recintos de masa baja"),
    61:(BARRIER,"descuento máximo"),62:(REDUCTION,"172/175"),63:(BARRIER,"ambas medias"),
    64:(REDUCTION,"arista ancla"),65:(BARRIER,"corte aleatorio por sitios"),
    66:(REDUCTION,"piso auxiliar"),67:(REDUCTION,"prefijos y núcleos"),
    68:(REDUCTION,"dos estados de paridad"),69:(REDUCTION,"retirada física")
}

def archived_cycle_scopes(cycles, files):
    out={}
    for n,(disposition, marker) in CASES.items():
        key=f"B{n:02}"
        rec=cycles[key]
        options=["terminal_audit.md","adversary.md",f"adversary_b{n}.md","adversary_report.md",
                 "adversary_audit.md","results_strategist.md","strategy_strategist.md"]
        if n==19:
            # The earlier strategist note at T=2449/100000 predates the redirection.
            path="proyecto/nexus_bound/cycles/b19/b09/RESULTS.md"
            pin="072092d9caabfa3f7d3bded85701f9ec3cf21eb68db0c5269da660aa9b457f34"
        else:
            path=next(r for option in options for r in rec["evidence"] if Path(r).name.lower()==option)
            pin=files[path]["sha256"]
        loc=OUT.parent.joinpath(*path.split("/")[1:]).resolve()
        assert loc.is_relative_to((OUT.parent/"nexus_bound"/"cycles"/key.lower()).resolve())
        raw=loc.read_bytes()
        assert sha256(raw).hexdigest()==pin
        lines=raw.decode("utf-8-sig").splitlines()
        hits=[(i,x) for i,x in enumerate(lines,1) if marker.casefold() in x.casefold() and not x.startswith("#")]
        assert hits, (key,marker)
        line, passage=hits[0]
        out[key]=dict(disposition=disposition,private_primary={"file":path,"sha256":pin,"line":line,
              "passage":passage,"passage_sha256":sha256(passage.encode()).hexdigest()},
              final_claim=rec["archived_result"]["source_conclusion"],adds_global_result=False)
    return out
