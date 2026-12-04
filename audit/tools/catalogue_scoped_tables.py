"""Locate statements about designated historical auxiliary constructions in the original
case tables, and find case-specific mathematical evidence in a cited primary object.

A raw claim label, the title and its status are excluded from passage matching.
The portable catalogue is compared field by field against the original eleven-column
table. A decision needs additional mathematical text from a source or a focal review.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import unicodedata
from census import OUT
from catalogue_selected_support import SHELF, archived

# These narrow casework programmes are independently indexed by mathematical object.
# Results on another object that occur in the same source table are excluded by IDs.
SUBJECTS={

 "albert_y_patrones":("AMP01:09","ocupaciones en los dos lados de patrones y polos de una plantilla de Albert, con sus presupuestos de borrado"),
 "doble_cobertura":("M201:222","clasificación de los bloques opuestos y patrones de una cobertura doble regular física, con todas las multiplicidades prescritas"),
 "restauracion_bloques":("SP01:12","precios de restitución de piezas separadas bajo una máscara, una ley de cuotas y una interfaz prescritas"),
 "ramas_y_centro":("SW01:07","curvas de selección del centro en las ramas de araña y conteo de incidencias del soporte con tres pares"),
 "campo_y_vaciado":("VH01:08","campo de los sitios vaciados y perfiles de ocupación en el control acoplado con 33 originales"),
 "cuotas_y_transporte":("KQ01:08","pago y obstrucciones por mezcla de cuotas sobre las interfaces de los bloques del separador prescrito"),
 "dos_restauraciones":("DS01:08","comparación de dos restauraciones de la misma ocupación con sus guardas de admisibilidad"),
 "historias_del_corte":("HC01:07","presupuestos detallados de amplitudes de reparación y cuotas puras de independencia"),
 "momentos_y_operadores":("CD03:07","pares de ramas y correlaciones de sitios antes y después de un giro en el corte físico"),
 "bispo_reconstruccion":("BP01:08","cálculos y presupuestos de las plantillas ponderadas de Vega de la fuente citada"),
 "siete_y_operadores":("SE01:10","ocupaciones que seleccionan siete sitios y tablas de sus componentes"),
 "consultas_y_cortes":("SM01:05","instancias físicas o formales individualizadas de las consultas de factibilidad de orden prescrito"),

 "nucleo":("O01:17","leyes de raíces con intercambio admisible, precios y controles del modelo de mitades extremas de cuatro sitios"),
 "extension":("O18:27","localización y cancelación de los intercambios del mismo perfil óptimo y contraejemplos a los criterios auxiliares"),
 "historias":("O28:29","condicionamiento de la ley de ocho posiciones y control físico de 33 originales"),
 "cuota_y_precio":("O62:64","techo de masa por precio del parcial y controles que delimitan las guardas de esa desigualdad"),
 "campo_y_cara":("O65:68","elevación a cuota fija de las mitades inducidas y comportamiento de las caras únicas tras promediar"),
 "own_l8_fibra":("O45:54","ley condicionada de ocho sitios, productos marcados e intercambio en la misma caja"),
 "bernstein_regional":("BR01:14","polarización de polinomios del operador regional y guardas para usar sus cajas de Bernstein"),
 "clases_r21":("O55:61","clases de precios y de vecindad seleccionada de una ocupación física óptima"),
 "tres_aristas":("MA01:09","dos paridades y masas de seis extremos en tres aristas marcadas"),
 "alternativas_y_elevaciones":("ALT01:04","mezclas cónicas de ramas de una consulta de soporte"),
 "leyes_de_receptores":("PO01:04","precio de un perfil receptor en realizaciones que comparten su ley media"),
 "segundas_identidades_r2":("RB01:03","marginales de marcas y conos de Gram en la exclusión de la celda de altura intermedia"),
 "motivo_y_balance_fisico":("JP01:11","balance de perfiles y cobertura de un motivo mediante precios exteriores"),
 "umbral_en_parejas":("TH01:07","coloración de una orilla por pares vecinos y su presupuesto de aristas monocromáticas"),
 "perfil_p6":("IP01:13","soportes de grado y datos de seis raíces de una relajación de patrones; independiente de la serie posterior del mismo prefijo"),
 "fronteras_regulares":("FR01:09","caras de una bisección binaria estable y sus intercambios en una componente regular"),
 "controles_lp":("A04:05","vectores y bases de las consultas lineales sobre el control indicado"),
 "grotzsch":("GR01:12","geometría de pesos y firmas en la plantilla de Grötzsch"),
 "rango_espectral":("ZE01:17","formas comprimidas y espectros de la cara de ocupaciones estudiada"),
 "recetas_grotzsch":("GRP03:10","elección de pivotes y retornos en un núcleo enviado a Grötzsch"),
 "edicion_pentagonos":("ED01:16","contactos e interfaces en una plantilla pentagonal con presupuesto de edición"),
 "leyes_de_polos":("AP01:07","ley de las firmas de polos y sus correlaciones"),
 "politopos":("V01:15","politopos de vecindades y reservas sobre los originales seleccionados"),
 "hall_hojas":("G07:19","clases de hojas seleccionadas, su flujo de Hall y los perfiles residuales"),
 "masa_original_d4":("AW01:08","poda y cortes circulares con presupuestos locales de masa"),
 "defecto_inducido":("MX01:11","motivos inducidos en una orilla y presupuesto de su defecto"),
 "captura_seleccion":("DG01:07","captura de ocupaciones por las ramas de coste de una selección de perfiles"),
 "potencial_y_centro":("DT01:08","retorno y balance de la ocupación relativa de una reserva"),
 "cuantiles_y_cintura":("BM01:07","cuantiles y huecos en una representación circular"),
 "recursos_kernel":("KC01:26","covarianzas y contracciones del operador de incidencia en el corte marcado"),
 "disjuncion_y_fusiones":("NK01:27","completación por disyunción y comparación de estrellas en torno al independiente fijado"),
 "dos_raices_y_aislados":("NK28:36","compra conjunta sobre dos raíces del núcleo y sus clases de aislados exteriores"),
 "estrellas_reciprocas":("NK37:53","presupuestos del perfil recíproco truncado y sus reparaciones"),
 "estrellas_corte":("NK54:64","cola de precios de la compra en estrellas del mismo corte"),
 "guardas_adicionales_tercio":("NK65:66","déficit de la regla recíproca antes de la compra truncada"),
 "intercambios_originales":("IX01:26","estabilidad de un perfil marcado frente a intercambios independientes; la garantía de una política espectral se refiere a otro procedimiento"),
 "ventanas_nueve":("WN01:10","nueve sitios en el soporte de la ocupación seleccionada; el teorema público de orden pequeño se refiere al soporte de las capacidades"),
 "momentos_regionales":("MG01:10","marginales de muestreo con marca medible y su extensión positiva a un orden superior"),
 "perfiles_high":("HY00:10","operadores de coste y perfiles formales de segundo momento sobre dos orillas"),
 "own_motivos":("O38:44","separación por motivos en una raíz marcada y perfiles físicos del protocolo de intercambios"),
 "ordenes_iniciales":("OF01:11","órdenes ordinarios fijados y datos de aristas internas de bisecciones enteras"),
 "positividad_literal":("FG01:08","filas singulares y productos de banderas con marca de la primera raíz"),
 "censos_disociados":("RG01:08","disociación de eventos de muestreo y factoraciones de una misma ley de raíces marcadas"),
 "fibra_l8":("X85:90","fibra de ocho posiciones con marginales identificados en el control de Clebsch"),
}
# The public companion has a different result with a potentially related guard.
# Its individual relation stays open until a separate equivalence is established.
RETAIN={"NK01","NK02","NK03","NK04","NK05","NK06","KC24","IX01","OF11","MG09","WN05","WN06"}

# Only these individual corroborating passages have been compared to their
# mathematical fields. Other automatically located snippets are pointers only.
REVIEWED_WITNESSES=set("""
AMP04 AMP07 AMP08 AMP09 M204 M207 M215
SP05 SP08 SW03 SW06 VH06 VH07 VH08
KQ02 KQ03 KQ04 KQ05 KQ06 KQ07 KQ08
DS02 DS04 BP08 SE02 SE03 SE04 SE06 SM04
O02 O03 O05 O06 O11 O14 O15 O16 O17 O20 O21 O22 O23 O24 O28 O29 O39 O45 O47 O48 O61 O62 O63 O64 O67 O68
KC02 KC03 KC04 KC05 KC06 KC10 KC13 KC15 KC17 KC19 KC22
NK10 NK11 NK14 NK17 NK27 NK31 NK34 NK36 NK38 NK42 NK45 NK47 NK51 NK52 NK54 NK55 NK59 NK60 NK61 NK62 NK63 NK64
IX04 IX09 IX10 IX13 IX17 IX21 IX25
WN01 WN03 WN04 WN08 WN09 WN10
MG01 MG02 MG03 MG06 MG07 MG08 MG10
HY02 HY03 HY04 HY06 HY07 HY08 HY09
O38 O41 O42 O44
OF01 OF02 OF07 OF08 OF09 OF10
FG01 FG05
RG02 RG04 RG05 RG06
X85 X88
BR02 BR03 BR09 BR10 BR13 BR14 O60
MA01 MA02 MA03 MA04 MA07 MA09
PO01 PO04 RB01 JP04 JP09 JP10 JP11
TH03 TH04 TH05 TH06 IP09 IP12
FR02 FR04 FR05 FR08 GR05
ZE13 ED07 ED08 ED11 AP05
V05 V06 V07 V08 V09 V10 V12
G09 G10 G14 G18 AW02 AW03 AW04 AW08
MX03 MX04 MX05 MX11
DG02 DG03 DG04 DG05 DG06 DG07 DT06 DT07
""".split())

def keys(r):
    a,b=r.split(":"); prefix,lo=re.fullmatch(r"([A-Z]+)(\d+)",a).groups()
    return {f"{prefix}{n:0{len(lo)}d}" for n in range(int(lo),int(b)+1)}

def fold(s):
    s=unicodedata.normalize("NFKC",s).lower()
    s=re.sub(r"\\(?:d|t)?frac\s*\{\s*(-?\d+)\s*\}\s*\{\s*(\d+)\s*\}",r"\1/\2",s)
    s=s.replace(r"\leq","≤").replace(r"\geq","≥").replace(r"\le","≤").replace(r"\ge","≥")
    s=re.sub(r"(?<=\d)\s*/\s*(?=\d)","/",s)
    return "".join(c for c in unicodedata.normalize("NFKD",s) if not unicodedata.combining(c))

def canonical_tokens(s):
    return re.findall(r"\d+/\d+|\d+|[a-z\u0370-\u03ff]{2,}",fold(s))

def markers(fields):
    numerals=set(); phrases=set()
    for field in fields:
        words=canonical_tokens(field)
        numerals.update(x for x in words if ("/" in x and not x.startswith("0/")) or (x.isdigit() and int(x)>=10))
        for i in range(len(words)-4):
            chunk=tuple(words[i:i+5])
            if sum(len(w) for w in chunk)>=20 and sum(w.isalpha() and len(w)>=4 for w in chunk)>=2:
                phrases.add(chunk)
    return numerals, phrases

@lru_cache(maxsize=500)
def primary_lines(lot,member,digest,length):
    data=archived(lot,member,digest,length)
    return [(n,s,canonical_tokens(s)) for n,s in data]

def locate(refs, fields):
    numerals,phrases=markers(fields)
    found=[]
    for r in refs:
        if not {"bytes","id","lote","ruta","sha256"} <= r.keys() or r["bytes"]>450000:
            continue
        if Path(r["ruta"]).suffix.lower() not in {".md",".tex",".txt",".py",".csv",".psv",".lean",".json"}:
            continue
        ls=primary_lines(r["lote"],r["ruta"],r["sha256"],r["bytes"])
        for j,(n,s,ws) in enumerate(ls):
            if len(ws)>8500:continue
            nums=numerals.intersection(ws)
            matches=set()
            for a in range(len(ws)-4):
                if (gram:=tuple(ws[a:a+5])) in phrases:
                    matches.add(gram)
            if not (nums or matches):continue
            # At least one exact nontrivial fraction, a large exact census count,
            # two independent numbers, or a full five-word mathematical fragment.
            rich=[z for z in nums if ("/" in z and len(z.split("/")[1])>=2 and len(z)>=4)
                  or (z.isdigit() and int(z)>=1000)]
            if not (rich or len(nums)>=2 or matches): continue
            score=(min(3,len(rich)),min(4,len(nums)),min(8,len(matches)))
            found.append((score,r["id"],n,dict(id=r["id"],archive=r["lote"],member=r["ruta"],
               bytes=r["bytes"],sha256=r["sha256"],line=n,
               matching_exact_values=sorted(nums),matching_fragments=[" ".join(x) for x in sorted(matches)[:3]],
               line_sha256=sha256(s.encode()).hexdigest(),line_excerpt=s[:780])))
    if not found: return []
    found.sort(key=lambda t:(t[0],t[1],-t[2]),reverse=True)
    return [t[3] for t in found[:2]]

def role(status):
    s=fold(status)
    if "conjetura" in s or "propuesta" in s or "activacion pendiente" in s:
        return "activación o extensión expresamente abierta en la ficha histórica"
    if "parcial" in s:
        return "certificado histórico parcial de la subfamilia indicada"
    if "experimento" in s or "muestreo" in s or "ensayo" in s:
        return "ensayo finito del procedimiento histórico"
    if "no-go" in s or "contraejemplo" in s or "refutacion" in s or "fallo" in s:
        return "barrera del procedimiento histórico bajo sus guardas originales"
    if "formal" in s or "relajacion" in s:
        return "resultado sobre un sistema auxiliar de momentos o una relajación"
    return "resultado auxiliar de la familia histórica con cuantificadores cotejados"

def scoped_tables():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    out={}
    for name,(ranges,scope) in SUBJECTS.items():
        eligible=keys(ranges)
        p=SHELF/"02_RESULTADOS"/(name+".psv"); raw=p.read_bytes()
        for ln,line in enumerate(raw.decode("utf-8-sig").splitlines(),1):
            c=line.split("|")
            if c[0] not in eligible: continue
            key=c[0]; card=cards["checkpoint/"+key]; s=card["statement_fields"]
            assert len(c)==11,key
            pairs={"nombre":1,"universo":2,"hipotesis":3,"consecuencia":4,"prueba":5,"estado":8,"limitaciones":10}
            assert all(s[k]==c[i] for k,i in pairs.items()),key
            refs={r["id"]:r for r in card["listed_sources"]+s["auditorias"] if "id" in r}
            witnesses=locate(refs.values(),[s[k] for k in ("universo","hipotesis","consecuencia","prueba")])
            if not witnesses:continue
            result=dict(primary_member=witnesses[0]["member"],primary_archive=witnesses[0]["archive"],
                primary_sha256=witnesses[0]["sha256"],mathematical_witnesses=witnesses,
                case_table=str(p),case_table_sha256=sha256(raw).hexdigest(),
                case_line=ln,case_line_sha256=sha256(line.encode()).hexdigest(),
                historical_universe=c[2],historical_hypotheses=c[3],historical_conclusion=c[4],
                historical_proof_outline=c[5],historical_restrictions=c[10],original_status=c[8],
                individual_dependencies=c[9],original_review_locator=c[7],
                archival_scope=scope,public_theorem_mapping=False,new_proof_validation=False)
            if key not in RETAIN and key in REVIEWED_WITNESSES:
                result.update(disposition=role(c[8]),location_note=scope+". "+
                    "Objeto: "+c[2]+". Alcance en la fuente: "+c[10])
            out[key]=result
    return out

if __name__=="__main__":
    d=scoped_tables()
    print(len(d),Counter(v.get("disposition","pending comparison") for v in d.values()))
