from write_results import gen
from common import *
def write_final():
    pure=F(12387,500000)
    gen(pure)
    old=(D/"RESULTS.md").read_text(encoding="utf-8").split("\n\n",1)[1]
    old=old.replace("La comprobación Lean de la tabla de este umbral está pendiente.","Las 410 entradas también se comprobaron en Lean antes de congelar el umbral híbrido. [Salida de la compilación y controles físicos](final_best.out).")
    ze=rd("hybrid_24773_1000000_receipt.json");cx=rd("cross_24773_1000000.json");le=rd("lean_receipt.json")
    assert le["beta"]=="24773/1000000" and le["certificate_sha256"]==ze["cert_sha256"]
    native=rd("master_A_24773_1000000_receipt.json")
    tables=sum(q["roots"] for q in cx["local_checks"]);sl=min(F(q["min_slack"]) for q in cx["local_checks"])
    top=f"""# Certificado global híbrido de orden ocho

Para todo grafo finito ponderado libre de triángulos, el certificado híbrido da **β ≤ 24773/1000000 = 0,024773**. La cota universal recibida en el proyecto, inferior a 0,0245, sigue siendo más fuerte. Para el objetivo 489/20000, el barrido global de este informe excluye cero hojas adicionales de la frontera heredada.

El verificador híbrido conserva la enumeración etiquetada, los conteos de órbitas, el levantamiento de banderas, las pruebas de bipartición y la exigencia de negatividad estricta del verificador en la revisión b4e09ef25b7f0998e0ae1c01c39f795f07902fdb. En dos sumandos activos utiliza la contracción derivada de la reserva de relleno del conjunto bipartito. Un segundo recuento construido por permutación verifica la selección de los factores SOS. Los 410 coeficientes del archivo final son estrictamente negativos. El máximo, en el tipo {ze['worst']}, es {ze['maximum']} ≈ {float(F(ze['maximum'])):.12g}. El archivo ocupa {ze['cert_bytes']:,} bytes y su SHA-256 es `{ze['cert_sha256']}`. [Certificado híbrido](cert_hybrid_24773_1000000.json) · [Verificador exacto](verify_hybrid.py) · [Recibo exclusivo del híbrido](hybrid_24773_1000000_receipt.json).

Los dos términos usan **δ=0, κ=1/2 y ρ̄=1/2**. El primero es la partición de dos raíces no adyacentes con bandera 6, λ=1/12 y θ=1480747023/1493633024. El segundo es la partición bipartita de tres raíces t3_0, bandera 3, λ=1/10 y θ=2054801055/2077308928. Para cada uno se comprueba que un cuártico tiene coeficientes de Bernstein no negativos en una subdivisión exacta de [0,1]. Con la implicación analítica del teorema de relleno, esto autoriza los nuevos coeficientes para todo el dominio. El tope de densidad usado aquí es el de Mantel. En la rama de desequilibrio negativo se tiene h menor que 1: h=1 cubriría el grafo entero con el conjunto bipartito y daría una mitad independiente. Los localizadores del grado y las filas de las cajas recibieron multiplicador cero. [Prueba del relleno](../audit/RegionalUP.lean) · [Parámetros efectivos](active_hybrid.json). Lean 4.21.0 comprobó el polinomio concreto de λ=1/12 en diez intervalos y el de λ=1/10 en once. [Instancia H6](../audit/Global24773H6.lean) · [Instancia H3](../audit/Global24773H3.lean).

En la ablación con los **mismos pesos y cuadrados**, restituir la penalización original en esos dos términos deja 232 de 410 coeficientes negativos y un máximo +0,000050990335, en el tipo 15. Volver a optimizar el catálogo nativo al umbral 0,024773 da techo racional {native['display']:+.9g} en la pasada registrada. Son resultados de ensayos finitos de separación. [Ablación con pesos fijos sobre el mismo SHA-256](ablation_fixed_weights.json) · [Reoptimización nativa](master_A_24773_1000000_receipt.json).

En 12 combinaciones de grafo y pesos se comprobaron {tables} instancias arraigadas exactas de las dos familias a la β física de cada ejemplo. La holgura mínima fue {sl}. En C₅ y el testigo asimétrico de siete vértices, la esperaza del polinomio con las fracciones del certificado coincide exactamente con la evaluación directa del grafón. [Controles físicos independientes](cross_24773_1000000.json). El módulo Lean 4.21.0 verifica el signo de las 410 entradas racionales a partir de sus numeradores de denominador común. La derivación de la tabla se comprueba en el verificador exacto de tipos. [GlobalN8.lean](GlobalN8.lean) · [Recibo Lean de la tabla](lean_receipt.json).

Para reproducir el resultado híbrido, ejecute `python -B verify_hybrid.py cert_hybrid_24773_1000000.json` desde este directorio. La prueba analítica y la transferencia de grafones a pesos finitos se aplican como se explica a continuación.

## Control independiente con el catálogo original

"""
    txt=(top+old).replace("esperaza","esperanza").replace("La solicitud de dividir por densidades disjuntas","La partición según la densidad")
    (D/"RESULTS.md").write_text(txt,encoding="utf-8")
if __name__=="__main__":write_final()


