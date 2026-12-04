"""Identify the independent-exchange and island lemmas with their exact guards."""
from catalogue_root_profiles import proof_passages
from census import OUT
import json

SPECS={
"IX01":("IX2",22,57,"(d+1)x <= 2A(d-A)","Regularidad, orden par y estabilidad frente a intercambios simples; no se usa ausencia de triángulos."),
"IX02":("IX2",83,95,"(delta+1)x","En el lado escogido aparecen el mínimo y la media de grados. La guarda A≤δ hace no negativo el factor δ−A."),
"IX03":("IX2",96,103,"A_S+A_T<=d","En un regular las dos orillas de la bisección óptima tienen igual coste; elegir una de las dos da el máximo interior ≤⌊d/2⌋."),
"IX05":("IX2",159,167,"máximo grado interior exactamente 3","Casos (24,8) y (20,7) con grado interior máximo a lo sumo dos; las conclusiones de descenso se refieren a estas orientaciones."),
"IX06":("IX2",168,194,"Delta=r(t-r)","El testigo en todo blow-up uniforme de Clebsch emplea una misma mitad; el primer descenso necesita radio t+1."),
"IX07":("IX2",236,255,"pL-qM-min(p,q)C","Muestreo uniforme en la vecindad mayor, para p,q positivos y la misma mitad óptima. El criterio es necesario."),
"IX08":("IX2",198,234,"Delta=10-5-7=-2","El cruce K3,3 menos dos aristas desciende aunque ningún intercambio con cruce completo lo haga; se especifica el testigo de dieciséis vértices."),
"IX11":("IX2",318,330,"capacidad 18 al tipo 6","La perturbación ponderada reduce la independencia, pero el intercambio de masa sesenta destruye la estabilidad."),
"IX12":("IX2",330,354,"3c+2f<=8","Mantener las capacidades seleccionadas del testigo y variar sólo el exterior impone independencia al menos seis sobre catorce."),
"IX14":("IX2",379,401,"16,520 inicios","Muestreo de regulares de órdenes 20,24,30; se conserva el tamaño del conjunto de pruebas y el carácter experimental."),
"IX16":("IX4",31,41,"1_{x no pertenece a U, y pertenece a V}","Saturar en el exterior o en el cruce preserva la estabilidad indicada al mantener el grafo sin triángulos. La submatriz inducida por S permanece fija."),
"IX18":("IX4",119,133,"B->D, E->G","En la cara g=0 se añaden las dos aristas permitidas y se usa un isomorfismo que preserva la mitad seleccionada. Requiere estabilidad e independencia ≤4/5 en masa dos."),
"IX19":("IX4",135,178,"w_C>=W/40","Con e,g positivos, la estabilidad y las restricciones sobre independientes dan las cuatro desigualdades lineales y los suelos de peso."),
"IX20":("IX4",180,206,"m=be+gx","La cara h=0 se trata tras descartar e=0 y g=0; se necesitan nueve pesos positivos para una eventual falsación del lema en esta plantilla."),
"IX22":("IX4",222,239,"m(t)=m-bt","Preservar grados en la dirección del núcleo no prueba que se conserve la estabilidad de intercambios, incluso manteniendo las dos masas."),
"IX23":("IX4",247,252,"-1_{uv en E}","El signo del término cuadrático permite dejar a lo sumo un tipo parcial en total, una vez escogidos soportes independientes de retirada y adición."),
"IX24":("IX4",253,267,"rango exacto","Sesenta y dos vértices antes y setenta y seis después de introducir cuatro restricciones; las verificaciones en vértices no cubren la energía en el interior."),
"IS02":("IS16",42,56,"κQ3","La guarda es 0<A y z<h≤1/2. En un certificado homogéneo la receta debe entrar con multiplicador κA y κ≥0."),
"IS03":("IS16",58,77,"3377/200000","Ejemplo de once tipos que compara con desigualdad estricta dos fórmulas de compra. Se proporciona una mitad física con su propio coste."),
"IS04":("IS16",96,129,"2/5-√970/160","Umbral exacto del cálculo convexo usando 27/1024; no pretende optimizar sobre todas las compras o grafos."),
"IS05":("AT5",48,61,"c_core(t)=t/2-2t^2","Densidad t del núcleo contando aristas una vez, con 2/9<t≤1/4. Separa la mitad independiente antes de aplicar el teorema publicado de Razborov."),
"IS06":("AT5",25,99,"1/50-U=(2/25)(1/4-t)(1-t)","Cada átomo de peso al menos 1/5 fuerza el objetivo ponderado por el teorema publicado, el antivecindario y la compra simétrica. La guarda no es la masa de un independiente arbitrario."),
"IS07":("AT2",16,103,"2*max_atom_weight<alpha(G)<2/5","Usa la independencia real a de la instancia. La conclusión es 1/50 cuando un mismo átomo tiene peso p≥a/2, incluidos los extremos."),
"IS08":("IS16",132,141,"(h-z)μ_C/(1-z-h)","Para una isla independiente no vacía de un contraejemplo de soporte mínimo y z<h≤1/2. La inducción se aplica sólo al residual propio."),
"IS09":("EXTVEG",76,142,"c-247/20250000","El margen es uniforme para parámetros d≥3, bajo las hipótesis de las variantes Vega ponderadas. Requiere la cobertura física anterior del tercio."),
"IS10":("EXTVEG",143,190,"0<=t<=6eta=247/3375000","Exterior arbitrario de masa t y núcleo con completación propia, grado interno y margen certificado. El tamaño del exterior está acotado explícitamente."),
"IS11":("EXTVEG",14,55,"1-z-h","Se usa el grado mínimo relativo del complemento seleccionado, además de las guardas escalares del lema de isla; no basta el grado global."),
"IS12":("EXTVEG",191,223,"no hay aristas dentro de Z","Requiere blow-up completo de Andrásfai e independiente añadido. El mapa se extiende por los tipos de vecindad y el caso está cubierto por BMRS."),
"IS13":("EXTVEG",225,243,"una2-coloración del C5","Mycielski sin centro admite homomorfismo al pentágono; al añadir el centro el grafo es de cromático cuatro. Se refuta la extensión del mapa."),
"IS14":("EXTVEG",245,275,"e(C)=40-5t+e(T)","El máximo ocho es para subgrafos inducidos ordinarios de Clebsch uniforme, sin permitir recortes fraccionarios de los tipos.")
}

def exchange_proofs():
    cards=json.loads((OUT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    items=proof_passages(cards,SPECS)
    for k,item in items.items():
        if k=="IX14": disposition="muestreo de intercambios de alcance finito documentado"
        elif k in {"IX06","IX08","IX11","IX12","IX22","IS13","IS14"}: disposition="barrera o control adverso de una operación de intercambio o de ampliación"
        elif k in {"IS09","IS10","IS11"}: disposition="consecuencia histórica con entrada de grado mínimo específica"
        elif k in {"IS06","IS07"}: disposition="criterio histórico para un átomo de peso grande con entrada publicada"
        else: disposition="lema de intercambio o de ampliación con guardas cotejadas"
        item["disposition"]=disposition
    return items
