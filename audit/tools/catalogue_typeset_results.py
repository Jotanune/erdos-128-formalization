"""Cross-index historical theorem environments with their actual quantified bodies."""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
from census import OUT

HISTORY=OUT.parent/"Checkpoint1/05_LATEX"
ENV=re.compile(r"\\begin\{(lem|prop|teo|obs)\}\[([^\]]+)\]([\s\S]*?)\\end\{\1\}")
CODES=re.compile(r"(?<![A-Z0-9])([A-Z]+)([0-9]+)(?:\s*--\s*(?:([A-Z]+))?([0-9]+))?(?![A-Z0-9])")
# These are explicit editorial decisions about the individual restricted result.
# A topic in this dictionary must still be a numbered member of a primary theorem
# with the specified mathematical marker inside its statement, not in its heading.
PRIVATE = {
    "ancla_albert": {
        "X137": ("U_k","Inmersiones inducidas de los grafos de Albert completos."),
        "X138": ("U_k","Piso de grado y casos de igualdad en grafos que contienen el modelo de Albert."),
        "X139": ("85037/262990","Ventana con copia designada del modelo de Albert de catorce sitios.")},
    "anclas_circulares": {
        "X130": ("F_d^k","Contactos en ventanas de una copia circular con cintura prescrita."),
        "X131": ("D(F)","Masa del núcleo determinada por el déficit total en esa copia circular."),
        "X132": ("d/N","Clasificación de igualdad en el piso de grado del modelo circular concreto."),
        "X133": ("6k-4","Familia de testigos de cintura impar superior parametrizada por k par.")},
    "arcos_bmrs": {
        "X127": ("ventana consecutiva","Formulación sobre arcos consecutivos del resultado circular externo."),
        "X128": ("249/12800","Reincorporación de masa en el caso concreto de cintura impar al menos nueve.")},
    "disjuncion": {
        "X110": ("3k-1","Estrellas del sistema de todos los k-subconjuntos en el núcleo de disjunción.")},
    "estabilidad_nueve_tipos": {
        "X124": ("arista contraída","Identificación de las matrices de compatibilidad de los modelos de nueve tipos."),
        "X125": ("nueve pesos","Separación cuantitativa del tercio para esos soportes de nueve tipos.")},
    "fibra_y_soportes": {
        "X119": ("familia","Minimax de una lista finita prefijada de soportes de incidencia.")},
    "correlacion_bloques": {
        "X148": ("A_1","Acoplamiento entre procedimientos de restauración prescritos por bloques disjuntos.")},
    "mascaras_y_seleccion": {
        "X150": ("captura","Criterios de captura por máscaras en una cara de máximos locales."),
        "X151": ("1/5","Captura de máscaras tras el presupuesto específico de borrado.")},
    "cobertura_doble": {
        "M218": ("\\kappa","Positividad de los tres coeficientes del subproblema de doble cobertura."),
        "X152": ("bosque lineal","Siete configuraciones de pares ausentes en la doble cobertura.")},
    "perfiles_presupuesto_y": {
        "X159": ("F_j","Momento de compra truncado para el presupuesto puro de una orilla."),
        "X160": ("0.0299634","Cero algebraico del presupuesto puro en la sección y igual a tres quintos.")},
    "positividad_literal": {
        f"X{i}":("q_{80f}","Representaciones por átomos de probabilidad en los dieciséis bloques del vector de la relajación original.")
        for i in range(165,169)},
    "transportar_marginal": {
        **{k:("M_{ij}","Sistema de polos de Albert de aridad arbitraria, con signos de incidencia prescritos.")
           for k in ["AP01","AP02","AP03","AP04","AP05","AP06","AP07","X153","X154"]},
        "X157": ("6369","Retorno en un núcleo mapeado a los polos anteriores y con densidad del host simetrizado prescrita."),
        "X158": ("1/1700","Brecha entre la mitad física y la envolvente con marginal centrado en el Clebsch perforado.")},
}
# Restricted auxiliary programmes with an explicitly printed statement in the old
# book. A group shares its mathematical subject, not a theorem-to-theorem equivalence.
def assignments(keys, marker, scope):
    return {key:(marker,scope) for key in keys.split()}

PRIVATE["CHECKPOINT1_ERDOS128"] = {
    **assignments("X19 X20","exactamente siete","Clasificación de la mitad óptima con exactamente siete originales en la araña especificada."),
    **assignments("X28","cara genérica","Concentración en la clase libre de una cara óptima seleccionada."),
    **assignments("X29","D(m)","Exactitud de la envolvente lagrangiana del problema con cuota variable."),
    **assignments("X34 X35","1/3200000","Cardinalidad del soporte de la ocupación bajo las guardas simultáneas de varianza y densidad."),
    **assignments("X37","ochenta funciones","Obstrucción simultánea a la combinación de las ochenta funciones de brecha especificadas."),
    **assignments("X44","patrones de hasta","Disociación de patrones hasta un orden fijado en la ley coloreada auxiliar."),
    **assignments("X45","lista iid","Separación probabilística para políticas de coloración condicionadas al tipo de raíces."),
    **assignments("X48","distancia circular","Cálculo exacto para circulantes uniformes de umbral en la distancia circular."),
    **assignments("X49","leyes de grafos","Diferencia entre optimizar antes y después de promediar en una ley de grafos etiquetados."),
    **assignments("X69 X70","envolvente convexa","Proyección de leyes muestreadas con vértices marcados en el politopo etiquetado."),
    **assignments("X72 X73 X74","sup","Penalización cuadrática de la cuota en la envolvente de Lagrange."),
    **assignments("X91 X92","emparejamiento","Emparejamientos inducidos y reserva a priori para los pares de sitios."),
    **assignments("X93 X94","envolvente convexa","Mínimo sobre la envolvente convexa de la lista de mitades de Clebsch y estabilidad de ese método."),
    **assignments("X100 X101","$P_6$","Perfiles de traslados en torno a un camino seleccionado y a sus ampliaciones."),
    **assignments("X102","nueve","Exclusión simultánea del producto de nueve bandas de ampliación del camino."),
}
PRIVATE["seis_originales"] = {
    **assignments("X103","camino","Separación de los intercambios en una ocupación óptima que induce un camino de seis sitios."),
    **assignments("X104","pentágon","Incidencia física de pentágonos en el original de soporte mínimo."),
    **assignments("X105","genéric","Clasificación de la ocupación canónica en la banda central tras perturbar genéricamente los pesos."),
}
PRIVATE["pentagonos"] = {
    **assignments("X120","1/336","Ventana con límite adicional sobre la masa de borrado de pentágonos y la varianza de grado."),
    **assignments("X121","167","Obstrucción de edición en la familia regular de construcciones de Mycielski iteradas."),
}
PRIVATE["rondas_originales"] = {
    **assignments("X122","fibras","Criterio diofántico de regularidad de las fibras de un ciclo prescrito."),
}
PRIVATE["bispo_y_lpr"] = {
    **assignments("X135","22,20,19","Umbrales por los tres parámetros en blow-ups ponderados de los grafos de Vega."),
}
PRIVATE["incidencias_nueve"] = {
    **assignments("X141 X142 X143","nueve originales","Ecuaciones de contacto de hojas e interiores de una ocupación que selecciona nueve originales."),
}
PRIVATE["potencial_y_centro"] = {
    **assignments("X144","flujo interior","Orden de submodularidad de las máscaras de un flujo interior prefijado."),
    **assignments("X146 X147","masa exterior","Precio exacto de fijar la masa exterior esperada en el grafo de control."),
}
PRIVATE["defecto_reponderado"] = {
    **assignments("X149","10^{-24}","Defecto del perfil bicolor de cuatro grados en el corte máximo prescrito."),
}
PRIVATE["transportar_marginal"].update(assignments("X155 X156","Gamma","Envolvente con marginal centrado, dual a la minimización del coste medio de dos mitades complementarias."))
# Additional individual restrictions checked in the printed mathematical text.
for name, cases in {
    "bispo_y_lpr":[("X134","4653/250000","Obstrucción al valor literal 1/[2(2k+1)²] para las variantes de Vega tratadas en esa versión."),
                   ("X136","1/403","Restitución en un núcleo de Vega con la cola y las capacidades del modelo indicadas.")],
    "mascaras_y_seleccion":[("X150","52 mitades","Clasificación de los óptimos del circulante ponderado de trece sitios con la reserva prescrita.")],
    "cuotas_transporte":[("X106","55-3","Umbral del coste de los tres bloques de masas prescritas en la prueba de restitución."),
        ("X107","mayor masa transportable","Masa transportable desde un perfil fijo a su complemento con las capacidades de ese perfil."),
        ("X108 X109","cargas","Incorporación cuantitativa de una familia de cargas en el flujo marginal. La existencia del flujo sin esta carga se trata en el artículo de inercia.")],
    "lista_grado_tercio":[("X161 X162",r"\delta_w\ge1/3","Listas de sitios saturados con grado mínimo de un tercio, incluidos el completado y sus multiplicidades."),
                           ("X163","2,2,1,1,2,1,2,2","Ganancia de la lista con seis o doce ocurrencias, conservando el grado de cada original.")],
    "rondas_originales":[("WR05","derivada","Derivadas de cada perturbación de masa en el Clebsch uniforme."),
                         ("WR06","1/64-t^2","Variación por traslado entre una pareja de sitios de Clebsch."),
                         ("WR07 WR08","generadores","Perturbación desde el Clebsch hacia un pentágono fijado y carácter de silla de la ponderación uniforme.")],
    "seis_originales":[("X104","homomorfismos","Densidad de pentágonos por sitio y arista de un soporte mínimo en función de su exceso.")],
    "CHECKPOINT1_ERDOS128":[("X66 X67","3684/739375","Control físico de 33 sitios con pesos fijados y clasificación de sus ocupaciones minimizantes."),
        ("X15 X16","Phi_v","Suma de presupuestos de raíz para las reservas de vecindad de una misma mitad óptima."),
        ("X21","independiente de originales","Empaquetamiento simultáneo de admisiones y completaciones en esa misma ocupación."),
        ("MX01 MX02","M_H=2P+4K","Recuento de caminos y parejas inducidas en la orilla interna y salto entre defecto nulo y positivo."),
        ("X50",r"\beta_t\sum_v","Energías a cuotas variables en función del defecto y de los grados de un extremo seleccionado."),
        ("X80","Q_N","Restitución de un independiente lleno con pago del campo de grados de su vecindad."),
        ("X81","p<d","Cancelación del término de energía residual entre las dos restituciones del perfil en la franja p<d≤1/2."),
        ("X82","1/8000000","Techo de masa por átomo en el mínimo ponderado con varianza pequeña y banda de densidad prescrita."),
        ("X83 X84","375/392","Piso cuantitativo de un flujo marginal en todas las aristas del mínimo, y su franja refinada de independencia."),
        ("X51","círculo","Compra física de media masa bajo una representación circular con condición de distancia."),
        ("X52","unión disjunta","Pérdida al completar pentágonos antes de calcular la densidad de una preimagen."),
        ("X86 X87","24K","Óptimos por etapas para la fibra marcada de Clebsch con cuatro raíces y marginales fijados."),
        ("X89","órbita","Relación entre la ley de una órbita con tres sitios residuales y sus columnas de ocho sitios."),
        ("X62","B_k(R)","Lema de optimización escalar del presupuesto de las arañas, parametrizado por aridad y densidad."),
        ("X63 X64 X65","2k+1","Descomposición de energía, coste de la cola y aplicación a la partición de araña especificada."),
        ("ZE03 ZE04 ZE05","modos ortonormales de la compresión","Proyección de la cara de ocupaciones en modos del operador comprimido y límites de ese criterio."),
        ("ZE10 ZE11","paridad par","Control finito de paridad con sus capacidades prescritas para una prueba de compresión."),
        ("RZ08","-3/2","Inviabilidad de la compra exterior de dos vecindades en el control regular; el objeto refutado es ese procedimiento."),
        ("X91 X92","transporte simétrico","Cota para inducir un par de aristas sin interacción al muestrear desde el mismo acoplamiento."),
        ("X79","63/5020","Restauración de una cola externa cuando el inducido admite el homomorfismo al sector indicado de Grötzsch."),
        ("KC14","autoadjuntos","Desigualdad de traza para dos operadores, sin hipótesis de conmutación."),
        ("KC25","t\\le","Test condicional de la covarianza proyectada y de los dos techos físicos en el corte fijado."),
        ("X10","9/200","Restricción de grado y varianza para la ocupación que selecciona nueve originales."),
        ("X56","107/1250","Máximo de la energía media de cuatro perfiles de Vega en función del presupuesto de holgura."),
        ("X57","42/125","Umbral de la política de diez mitades en los pesos compatibles de Grötzsch."),
        ("MA05","tres aristas disjuntas","Imposibilidad de una ocupación óptima regular y positiva inducida por tres aristas disjuntas."),
        ("X59","d_L(i)-d_R(i)","Ley de umbral simétrica con marginal centrado bajo la descomposición X,L,R."),
        ("X60","31/300","Aplicación del ancla de signos sobre una orilla bipartita equilibrada y cuatro guardas locales.")],
}.items():
    dest=PRIVATE.setdefault(name,{})
    for identifiers,marker,reason in cases:
        for identifier in identifiers.split():
            dest[identifier]=(marker,reason)


for name, cases in {
    "CHECKPOINT1_ERDOS128": [
        ("IS01", "z<h", "Relleno tras reservar un independiente Z y su vecindad íntegra, incluidos los dos órdenes posibles de sus masas."),
        ("X25", "2}{27", "Desigualdad de varianza que conserva en cada átomo la fracción con denominador d_v−p_v."),
        ("X27", "p\\ge2b", "Exceso sobre 1/50 y borrado en un contraejemplo con soporte mínimo; el límite del número de originales se refiere al grafo anterior al refinamiento."),
        ("X43", "E(s_i)^3", "Mejora cúbica a cuota fija para una familia de reservas simultáneamente admisibles en las dos orientaciones."),
        ("X54", "3/6250", "Varianza del campo de una ocupación óptima a densidad al menos nueve veinticincoavos y bajo el techo de varianza prescrito."),
        ("X55", "3/2500", "Energía del baricentro y dispersión del balance de holguras sujeto a las mismas dos guardas."),
        ("X90", "10^{-18}", "Separación de las cuatro leyes de siete sitios del control, condicionadas al evento de raíces especificado."),
        ("X95", "r^4/4", "Descenso de energía a cuota fija con reserva física positiva en ambas orientaciones."),
        ("X101", "-2247/10^7", "Cota negativa para el cono de dos adjuntos a escala uno en el cubo tridimensional de radio 1/32768."),
        ("I05", "cociente de fusión", "Coste mínimo de levantar la proyección de una mitad óptima en la fusión de una noarista."),
        ("KC18", r"pD\mathcal A\mathcal N", "Restricción homogénea de grado doce entre la covarianza cruzada, el grado interior y el cuarto momento de la partición especificada."),
        ("X12", "originales llenos", "Masa permanentemente llena cuando todas las ocupaciones de energía mínima forman una única cara."),
        ("MA06", "inducir un matching", "Exclusión de una ocupación regular con soporte inducido formado por un emparejamiento, en un contraejemplo estricto.")],
    "defecto_reponderado": [("VD04", "10^{-5}", "Mejora de un corte prescrito de masa dos quintos cuando sus grados se encuentran a distancia a lo sumo 10⁻⁷ de los cuatro centros.")],
    "disjuncion": [
        ("NK01", "soportes disjuntos", "Completación del exterior de un independiente por pares de soportes disjuntos, con umbral de un tercio en cada fila."),
        ("NK02", "soportes exteriores eran distintos", "Inyectividad de los soportes del exterior en el mínimo ponderado antes de la completación."),
        ("X111", "J_v(f)", "Coste de una fuente que devuelve exactamente el perfil f tras repartir una capacidad entre receptores independientes anticompletos al sitio eliminado.")],
    "perfiles_presupuesto_y": [("HY00", "F_j(a)", "Compra truncada en la orilla de mayor masa; la desigualdad integrada es estricta para exceso estricto sobre el umbral.")],
    "perturbaciones_norin": [
        ("X116", "d_F(i)+d_F(k)", "Descuento por aristas borradas con cota de codegrado en las añadidas y ley de ocupaciones relativa a las borradas."),
        ("X117", "9/50", "Dos leyes de ocupación en las cajas de masas del pentágono y la ampliación por estrellas del Petersen."),
        ("X118", "49/512000", "Radios de edición explícitos al pentágono y al Petersen con error prescrito simultáneamente en las aristas y masas de las clases.")],
    "potencial_y_centro": [
        ("DT02", r"\Psi(R)/r", "Desigualdad de Hall con el término de holgura exacto para una fuente en la cara cerrada y flujo estrictamente positivo en su interior."),
        ("DT03", r"H(A)=-\Psi", "Cambio exacto del coste al completar un subconjunto con un solo flujo fijado de antemano.")],
}.items():
    for key, marker, scope in cases:
        PRIVATE.setdefault(name,{})[key]=marker,scope

# Exact list of sources included in the old book. Filenames are resolved only
# below 05_LATEX. The catalogue and the book have different identifiers and scopes.
def codes(opt):
    out=[]
    for pre,n,other,m in CODES.findall(opt):
        out.append(pre+n)
        if m and (not other or other==pre) and 0<=int(m)-int(n)<=20:
            out.extend(pre+str(j).zfill(len(n)) for j in range(int(n)+1,int(m)+1))
        elif m and other:
            out.append(other+m)
    return list(dict.fromkeys(out))


def typeset_results():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    main=HISTORY/"CHECKPOINT1_ERDOS128.tex"
    names={main.stem,*re.findall(r"\\input\{(?:05_LATEX/)?([A-Za-z0-9_]+?)(?:\.tex)?\}",main.read_text(encoding="utf-8-sig"))}
    names.discard("fuentes")
    indexed=defaultdict(list)
    for name in sorted(names):
        f=HISTORY/(name+".tex")
        data=f.read_bytes()
        s=data.decode("utf-8-sig")
        for m in ENV.finditer(s):
            env,title,body=m.groups()
            body=body.strip()
            keys=[key for key in codes(title) if "checkpoint/"+key in cards]
            if not keys or len(body)<30:
                continue
            first=s[:m.start()].count("\n")+1
            last=first+m[0].count("\n")
            next_env=re.search(r"\\(?:begin\{(?:lem|teo|prop|obs)\}|(?:sub)*section\b|end\{document\})",s[m.end():])
            end=m.end()+(next_env.start() if next_env else len(s)-m.end())
            proof_section=s[m.end():end].strip()
            obj=dict(file=str(f),file_sha256=sha256(data).hexdigest(),
                     first_line=first,last_line=last,kind=env,title=title,identifiers_in_header=keys,
                     statement_tex=body,statement_sha256=sha256(body.encode()).hexdigest(),
                     following_passage_sha256=sha256(proof_section.encode()).hexdigest(),
                     following_passage_last_line=s[:end].count("\n")+1)
            for k in keys:
                row=dict(obj)
                if k in PRIVATE.get(name,{}):
                    needle, decision = PRIVATE[name][k]
                    # If the historic environment groups claims, its body is
                    # the collective theorem; keep the individual catalogue
                    # guards and its own consequence as separate fields.
                    if needle.lower() in body.lower():
                        row["private_scope"]=decision
                        row["primary_statement_marker"]=needle
                indexed[k].append(row)
    result={}
    for k,locations in indexed.items():
        fields=cards["checkpoint/"+k]["statement_fields"]
        result[k]=dict(typeset_archive=locations,individual_domain=fields["universo"],
                       individual_hypotheses=fields["hipotesis"],individual_conclusion=fields["consecuencia"],
                       individual_proof_description=fields["prueba"],individual_limits=fields["limitaciones"])
        reasons=[x["private_scope"] for x in locations if "private_scope" in x]
        if reasons:
            result[k]["editorial_private_scope"]=reasons[0]
    return result


if __name__=="__main__":
    d=typeset_results()
    p=OUT/"build/catalogue-historical-theorem-passages.json"
    p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print("Individually indexed",len(d),"explicit supplementary loci",sum("editorial_private_scope" in v for v in d.values()))
