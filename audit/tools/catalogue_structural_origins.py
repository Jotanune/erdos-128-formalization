"""Tie selected historical structural propositions to specific proof passages."""
from pathlib import Path
from hashlib import sha256
import json
from catalogue_review_records import INDEX, reference
from census import OUT

# Source file index, permitted line interval and a technical marker in the actual body.
CASES={
 "B11":(1,88,97,"(23/25)p+epsilon/p"),
 "HALL":(0,1469,1471,"transporte simétrico"),
 "OWN":(0,922,932,"parciales"),
 "SEPARADORES":(0,12,25,"grado tres"),
 "SIGNLESS":(0,17,25,"15/94"),
 "PRESUPUESTO-OBSERVADO":(1,23,29,"43/100"),
 "IP62-TRES-PIEZAS":(0,3,7,"a lo sumo tres piezas"),
 "IP63-TRASLADO":(0,2,9,"a lo sumo dos sitios"),
 "IP51-REPARACION":(0,3,10,"cuarto autovalor"),
 "AUX-C5-OWN-INVERSA":(0,8,18,"C(a-b)>=2b^2"),
 "AUX-OR23":(0,4,50,"37217/2000000"),
 "AUX-OR24":(0,8,22,"19/1000"),
 "AUX-CLEBSCH-MATCH":(0,14,26,"1/64"),
 "AUX-CLEBSCH-P4-PESOS":(0,105,129,"(11,6,1,14)"),
 "AUX-BP-GAP":(1,4,12,"tres estados efectivos independientes"),
 "AUX-BP-CAPTURABLE":(0,8,43,"tres estados independientes"),
 "AUX-BOSQUE-RESERVA":(0,12,28,"bosque"),
 "AUX-CROM-RESERVA":(0,29,46,"3-coloreable"),
 "AUX-PARES-MOVIMIENTO":(1,54,68,"f+t"),
 "AUX-ADMISION-A18":(0,9,38,"d_S(s)=tau>0")
}
PUB={
 "B11":("main","main_paper",r"(23/25)u+\gamma/u",r"(23/25)u+\gamma/u","Piso individual del grado de cada sitio positivo del soporte mínimo."),
 "HALL":("inertia","companions/companion_03_inertia_structure","Lean proves strict Hall expansion","Lean demuestra la desigualdad estricta de Hall","El Hall estricto en independientes y el transporte simétrico se construyen en la sección de soporte mínimo. El flujo de marginal w implica la desigualdad de Hall para todo conjunto."),
 "OWN":("main","main_paper","On an exchange line","Al transferir masa","La condición de primer orden y la reducción por intercambio se dan en el texto. El criterio cuadrático global es la identidad E(g)−E(f)=(Af)ᵀ(g−f)+E(g−f), y dos sitios parciales adyacentes tendrían curvatura estrictamente negativa para un intercambio interior."),
 "SEPARADORES":("inertia","companions/companion_03_inertia_structure","Use the four-vertex separator bound","Usemos la cota de separadores de cuatro","La exclusión de dos componentes con aristas entra en el teorema de anchura. La descripción adicional del único vértice aislado al retirar un separador de tres se conserva en las líneas de la prueba histórica."),
 "SIGNLESS":("main","main_paper","the normalized signless operator of a blow-up","el operador sin signo normalizado","Cotas del autovalor mínimo ponderado. El valor 15/94 usa la publicación de BCLNV y 7/50 la prepublicación de CCZ."),
 "PRESUPUESTO-OBSERVADO":("main","main_paper","The same estimates allow a small excess","El argumento admite un pequeño exceso","La transferencia en el mismo corte acepta i≤401/10000 y la corrección (43/100)(i−1/25) positiva.")
}
PRIVATE={
 "IP62-TRES-PIEZAS":"Compra con cuota individual fija en cada una de hasta tres piezas de arista o pentágono.",
 "IP63-TRASLADO":"Baricentro puntual para hasta tres piezas mediante un traslado entre hasta dos tipos; las cuotas individuales pueden cambiar.",
 "AUX-C5-OWN-INVERSA":"Caracterización inversa de las capacidades de un pentágono con perfil prescrito.",
 "AUX-OR23":"Una mitad integral internamente regular con campo c en la franja estrecha.",
 "AUX-OR24":"Ventana ampliada de la misma política sobre una mitad internamente regular.",
 "AUX-CLEBSCH-MATCH":"Selección transversal de todo emparejamiento perfecto en el Clebsch uniforme; alcance de control finito.",
 "AUX-CLEBSCH-P4-PESOS":"Una partición concreta de Clebsch en cuatro caminos, cada uno con masas iguales por sitio.",
 "AUX-BP-GAP":"Precio positivo de un vaciado capturable en una cara de tres estados.",
 "AUX-BP-CAPTURABLE":"Imposibilidad de un balance de precios capturable en los tres estados sin vaciar los sitios requeridos.",
 "AUX-BOSQUE-RESERVA":"Esparsificación del exceso de un transporte con su mismo perfil, orientación y reserva.",
 "AUX-CROM-RESERVA":"La representación de la ocupación con reserva positiva en cada arista obliga a tres colores.",
 "AUX-PARES-MOVIMIENTO":"Transferencia entre parciales adyacentes en la orientación con propietario, con la misma caja y masa.",
 "AUX-ADMISION-A18":"Presupuesto del cono de admisión por debajo del umbral en una mitad integral regular."
}


for key, first, last, marker, scope in (
    ("OWN-PAREJA-UNICA",3,11,"p(S)=p(T)=1","Restricción de rango a partir de una única pareja complementaria en una cara de óptimos binarios internamente regulares."),
    ("OWN-TRES-TRES",3,9,"5/256","Orientación de tres componentes en cada una de dos mitades binarias de igual grado."),
    ("OWN-ORDEN",3,9,"13312","Restricción del orden tras la segunda maximización de los pesos y regularidad de todas las mitades extremas."),
    ("OWN-RAZONES",3,15,"(112,3)","Lista diofántica de pesos de razón entera en la rama de mitades binarias regulares."),
    ("OWN-37-74",3,13,"34","Eliminación de dos multiplicidades extremas de los sitios ligeros en las razones tres y seis."),
    ("OWN-N12",3,12,"1/312","Exclusión de doce ligeros en la fila de razón cinco y denominador 312."),
    ("AGF-A2-IND",8,12,"k_i","Completación entera de un independiente en bloques de seis sitios, con cero, una o dos compras por bloque."),
    ("AGF-B",136,154,"etiquetado coherente","Cierre del levantamiento pentagonal cuando todo el exterior respeta las clases vecinas según la asignación indicada."),
    ("F-PETERSEN",7,20,"Petersen","La vecindad cerrada del pentágono sin copia del modelo duplicado admite una proyección al Petersen."),
    ("F-UNIF",39,50,"capacidades uniformes","Cota exacta para capacidades uniformes cuando no hay copia inyectiva del pentágono con un sitio duplicado."),
    ("F-023",35,42,"1/14","Cota 23/1000 cuando el soporte evita ese modelo y las capacidades no superan 1/14."),
    ("F150",29,42,"e_K(I)+t","Devolución de tres ocupaciones por bloque tras fijar una mitad entera en el exterior del empaquetamiento."),
    ("F150-DESCENSO",41,57,"840t>13n-950","Desigualdad de tamaño que todo empaquetamiento maximal debe cumplir en un exceso de orden par."),
    ("SAT-DEFICIT",3,13,"s_Q(x)=2","Proyección a cinco clases de las trazas saturadas y pago del vértice borrado por el déficit del bloque."),
    ("SAT-MARCO",17,27,"3t/4","Resultado de compatibilidad para bloques con al menos tres cuartas partes de conexiones perfectas y caso límite con vuelta incompatible."),
    ("SAT-PAGO",3,14,"3t/4","Compra entera de tres sitios por bloque con residuo vacío o suficientemente pequeño y libre del modelo duplicado."),
    ("CLEBSCH-ORBITAS",3,13,"(4,1)","Mitades de Clebsch con capacidades invariantes bajo uno de los tres tipos especificados de permutación."),
    ("AUX-CLEBSCH-PAREJAS",130,140,"w_{x+g_j}","Ocho capacidades de pareja arbitrarias, invariantes al sumar el mismo generador fijado de Clebsch."),
):
    CASES[key]=(0,first,last,marker)
    PRIVATE[key]=scope


CASES.update({
    "K01":(0,68,95,"umbrales legales"),
    "K03":(0,3,11,"kappa estrictamente positivo"),
    "C5-IGUALDAD":(0,82,92,"1/50"),
    "SIGNLESS-HSL":(0,10,26,"Q_wz=2cz=8bz"),
    "MAX-GRADO-DOS":(0,8,30,"maximal TF por adición"),
})
PUB.update({
    "K01":("inertia","companions/companion_03_inertia_structure",
           "At the same local maximum one can also select a law","En ese mismo máximo se pueden escoger",
           "En el mismo máximo local interior se eligen conjuntamente mitades extremas y precios legales con holgura esperada constante en cada sitio."),
    "K03":("inertia","companions/companion_03_inertia_structure",
           "the price can always be taken at the upper endpoint","es posible fijar siempre el umbral superior",
           "Para el máximo positivo se selecciona una ley al umbral superior con holgura positiva en todo sitio. Ello incluye la aplicación histórica restringida a mitades binarias."),
    "C5-IGUALDAD":("rigidity","companions/companion_02_rigidity",
           "then $W$ is a pullback of a complete balanced blow-up","procede de un inflado completo y equilibrado",
           "El recíproco del teorema de igualdad da β=1/50 para el pentágono equilibrado. El reparto de los pesos de una clase en gemelos independientes deja invariantes cuota y energía."),
})
PRIVATE["MAX-GRADO-DOS"]="Clasificación del soporte ya maximal por adición de aristas con un sitio de grado a lo sumo dos; este paso da la guarda de grado mínimo tres."

def structural_origins():
    records=json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    outputs={}
    for r in records:
        if not r["id"].startswith("MONEST-"):continue
        k=r["id"][7:]
        if k not in CASES:continue
        idx,a,b,marker=CASES[k];ref=reference(r["fuentes"][idx])
        assert ref is not None
        p=Path(ref["path"]);ls=p.read_text("utf-8-sig").splitlines();b=min(b,len(ls))
        passage="\n".join(ls[a-1:b])
        if marker.lower() not in passage.lower():continue
        v=dict(primary_document=str(p),primary_sha256=ref["sha256"],first_line=a,last_line=b,
               mathematical_marker=marker,passage_sha256=sha256(passage.encode()).hexdigest(),
               primary_excerpt=passage[:2200],historical_hypotheses=r["hipotesis"],
               historical_statement=r["enunciado"],historical_limitations=r["limitaciones"],
               historical_dependencies=r["dependencias"],historical_proof=r["prueba"],original_grade=r["estado"],
               new_proof_validation=False)
        if k in PUBLIC_KEYS:
            article,folder,en,es,note=PUB[k];loc={}
            for lang,needle in (("en",en),("es",es)):
                f=OUT/folder/lang/(article+"_"+lang+".tex")
                hs=[(n,t) for n,t in enumerate(f.read_text("utf-8").splitlines(),1) if needle in t]
                if len(hs)!=1:continue
                n,t=hs[0]
                loc[lang]=dict(file=f.relative_to(OUT).as_posix(),line=n,paragraph_sha256=sha256(t.encode()).hexdigest())
            if len(loc)==2:
                v.update(disposition="alcance estructural localizado en el artículo",
                    article=article,primary_bilingual_paragraph=loc,location_note=note)
        elif k=="SIGNLESS-HSL":
            v.update(disposition="hipótesis espectral auxiliar abierta en el expediente",
                     location_note="La pareja binaria c-regular produce el autovector de autovalor 8β. Falta demostrar que su autovalor sea el mínimo para invocar BCLNV en esa rama.",
                     public_theorem_mapping=False)
        elif k in PRIVATE:
            v.update(disposition="resultado auxiliar de modelos o perfiles concretos conservado en el archivo",
                     location_note=PRIVATE[k]+" "+r["limitaciones"],public_theorem_mapping=False)
        outputs[r["id"]]=v
    return outputs

PUBLIC_KEYS=set(PUB)
if __name__=="__main__":
    d=structural_origins();print(len(d),sum("disposition" in t for t in d.values()))
    print("unmatched", sorted(set(CASES)-{k[7:] for k in d}));print("pending", [k for k,t in d.items() if "disposition" not in t])
