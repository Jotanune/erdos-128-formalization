"""Shared final pass for the bilingual source generator and existing editions."""
from pathlib import Path
import re

def polished(key, lang, text):
    spanish = lang == "es"
    if key=="main":
        census_line = ("Las regiones originales pendientes pasaron de 123 a 57" if spanish else
                       "The number of original open regions fell from 123 to 57")
        account = (r"La primera reducción dejó 57 de las 123 regiones originales. Al terminar la poda quedaban 44 regiones, repartidas en 489 subcajas con 5.888 hojas. Una réplica independiente verificó las 16.661/16.661 exclusiones terminales, entre ellas 14 cajas vacías, y recuperó exactamente esas 5.888 hojas. Las exclusiones siguientes redujeron la frontera a 19 regiones originales, con 4.075 hojas en 91 subcajas heredadas. Se cerraron todas las subcajas de $j$ alto con extremo inferior en $z$ al menos $3/4$." if spanish else
                   r"The first reduction left 57 of the 123 original regions. At the end of pruning, 44 regions remained, containing 5,888 leaves in 489 subboxes. An independent replay checked all 16,661/16,661 terminal exclusions, including 14 empty boxes, and recovered exactly those 5,888 leaves. Subsequent exclusions reduced the frontier to 19 original regions, with 4,075 leaves in 91 inherited subboxes. Every high-$j$ subbox with lower $z$-endpoint at least $3/4$ was closed.")
        if census_line in text:
            text=re.sub(r"(?m)^"+re.escape(census_line)+r"[^\n]*$",lambda _:account,text)
        assert account in text
        original = "El desarrollo formal consta de 94 módulos" if spanish else "The formal development contains 94 modules"
        scoped = "La biblioteca espectral original consta de 94 módulos" if spanish else "The original spectral library contains 94 modules"
        text = text.replace(original, scoped)
        assert scoped in text
        census_old = ("En el censo de 1.945 grafos ponderados distintos el máximo exacto" if spanish else
                      "Over the census of 1,945 distinct weighted graphs the exact maximum")
        census_new = ("El censo contiene 1.945 entradas. Dos de ellas representan el mismo grafo de Petersen etiquetado, con pesos enteros constantes 1 y 300. Al normalizar los pesos quedan 1.944 grafos ponderados etiquetados. El máximo exacto" if spanish else
                      "The census contains 1,945 entries. Two represent the same labelled Petersen graph, once with integer weights one and once with integer weights 300. Normalizing the weights leaves 1,944 labelled weighted graphs. The exact maximum")
        text = text.replace(census_old, census_new)
        assert census_new in text
        text = text.replace("All 1,703 distinct searched instances","All 1,703 archived search instances")
        text = text.replace("En las 1.703 instancias distintas exploradas", "En las 1.703 instancias archivadas")
        bank_start = "En las 1.703 instancias archivadas" if spanish else "All 1,703 archived search instances"
        trial_note = (r"Para comprobar un certificado centrado, sea $p$ el sitio eliminado, de peso entero $u_p>0$, y sea $a$ el vector de los demás pesos enteros. La tabla racional da un Gram $R$ de diagonal unidad con $a^\top R a=u_p^2$. Su positividad se comprueba restando un Gram racional y verificando que el residuo es simétrico, de diagonal no negativa y diagonalmente dominante. Para completar la matriz se añade la columna $-Ra/u_p$ y se fija la última entrada diagonal en uno. La nueva forma cuadrática vale $(v-ta/u_p)^\top R(v-ta/u_p)$ sobre el vector $(v,t)$, y la matriz anula el vector de pesos $(a,u_p)$. El coste se evalúa sobre las aristas con los pesos normalizados. En el control uniforme de Higman--Sims, el modo de signos $+1,-1$ tiene media cero, pues su valor propio es distinto del grado. Su Gram alcanza la cota inferior del problema sin centrar."
                      if spanish else
                      r"To check a centered certificate, let $p$ be the deleted site, of integer weight $u_p>0$, and let $a$ be the vector of the other integer weights. The rational table gives a unit-diagonal Gram $R$ with $a^\top R a=u_p^2$. Positivity follows by subtracting a rational Gram and checking that the symmetric remainder is diagonally dominant with nonnegative diagonal. Append the column $-Ra/u_p$ and set the last diagonal entry to one. The new quadratic form at $(v,t)$ is $(v-ta/u_p)^\top R(v-ta/u_p)$, and the matrix kills the weight vector $(a,u_p)$. We evaluate its cost on the edges with normalized weights. For uniform Higman--Sims, the sign mode has mean zero because its eigenvalue differs from the degree. Its Gram attains the lower bound for the uncentered problem.")
        assert text.count(bank_start)==1
        if trial_note not in text:
            text=text.replace(bank_start,trial_note+"\n\n"+bank_start,1)
        table_note = ("La tabla de datos anexa conserva las fracciones y ambos extremos esféricos." if spanish else
                      "Exact rational entries and both spherical endpoints are in the ancillary control table.")
        halves_note = (r"En \texttt{anc/physical-halves.json} se dan las aristas, los pesos y una mitad de coste igual al extremo superior de cada fila. Si los pesos enteros suman $N$, basta buscar un minimizador con un solo sitio parcial a lo sumo. Una vez elegidos los sitios llenos y el sitio parcial, la cuota determina todas las ocupaciones y los $2Nf_i$ son enteros. Por tanto, $4N^2E(f)$ se compara con el umbral en aritmética entera. Se descarta una rama cuando las aristas ya pagadas y el coste mínimo de completar la cuota alcanzan la cota inferior. El grafo de Wagner de cien sitios se reduce a sus ocho clases de gemelos. En Higman--Sims se aplica el certificado espectral exacto de la sección~\ref{sec:sdp}." if spanish else
                      r"The file \texttt{anc/physical-halves.json} gives the edges, weights and a half attaining the upper endpoint of each row. When the integer weights sum to $N$, we may choose a minimizer with at most one partially occupied site. Once the full sites and the partial site have been chosen, the quota fixes every occupancy and each $2Nf_i$ is integral. Thus the comparison with the proposed lower bound for $4N^2E(f)$ uses integers. A branch can be discarded as soon as the cost already incurred and the least cost of filling the remaining quota reach the lower bound. The hundred-site Wagner graph reduces to its eight twin classes. For Higman--Sims we use the exact spectral certificate in Section~\ref{sec:sdp}.")
        assert text.count(table_note)==1
        if halves_note not in text:
            text=text.replace(table_note,table_note+"\n\n"+halves_note,1)

    # The English tarball can be extracted anywhere and reproduce the distributed bytes.
    identity = r"\ifdefined\pdftrailerid\pdftrailerid{}\fi"
    if identity not in text:
        marker = r"\pdfoutput=1"
        assert marker in text
        text = text.replace(marker, "\n".join((marker,
            r"\ifdefined\pdfinfoomitdate\pdfinfoomitdate=1\fi", identity,
            r"\ifdefined\pdfsuppressptexinfo\pdfsuppressptexinfo=15\fi")), 1)
    if key == "main":
        from catalogue_literature import add_paragraph
        text = add_paragraph(text,lang)
    if key == "main" and "]{geometry}" not in text:
        text = text.replace(r"\usepackage{lmodern}", r"\usepackage{lmodern}" + "\n" + r"\usepackage[letterpaper,hmargin=1.38in,vmargin=1.0in,includeheadfoot]{geometry}")
    if key == "rigidity":
        begin=text.index(r"\begin{cor}\label{r:window}")
        end=text.index(r"\end{proof}",begin)
        section=text[begin:end]
        finite=("para grafos finitos ponderados sin triángulos." if spanish else
                "for finite weighted triangle-free graphs.")
        expanded=("tanto para grafos finitos ponderados sin triángulos como para grafones sin triángulos en el intervalo unidad." if spanish else
                  "for finite weighted triangle-free graphs and for triangle-free graphons on the unit interval.")
        assert finite in section or expanded in section
        section=section.replace(finite,expanded,1)
        transfer=(r"Fijemos ahora ese mismo $\varepsilon$ y un grafón con $\alpha(W)\ge a-\varepsilon$. Tomemos un conjunto independiente de medida $\alpha(W)$. En la construcción de piezas marcadas, la parte independiente del aproximante tiene exactamente esa medida, incluso cuando vale $a-\varepsilon$. La conclusión finita da una mitad de coste a lo sumo $c$. El error en el coste tiende a cero con la distancia de corte, de modo que $\beta(W)\le c$." if spanish else
                  r"Fix this $\varepsilon$ and let $W$ have $\alpha(W)\ge a-\varepsilon$. Choose an independent set attaining $\alpha(W)$. In the marked-cell construction the independent shore of the approximant has precisely this mass, including at the endpoint $a-\varepsilon$. The finite result bounds its half energy by $c$. As the cut error tends to zero, continuity gives $\beta(W)\le c$.")
        if transfer not in section:
            section=section.rstrip()+"\n\n"+transfer+"\n"
        text=text[:begin]+section+text[end:]
    if key == "cayley" and spanish:
        text = text.replace("define un automorfismo de cuerpos", "es un automorfismo de cuerpos")
    if key == "rigidity":
        text = text.replace(r"\sum_{s\sim t}^{\rm unordered}", r"\sum_{\{s,t\}\in E(Q_3)}")
        anchor = r"\begin{equation}\label{r:cubeineq}"
        note = ("Aquí $Q_3$ es el cubo de Hamming y cada arista se cuenta una vez."
                if spanish else "Here $Q_3$ is the Hamming cube and each edge is counted once.")
        text = text.replace(note + "\n", "").replace("\n" + note, "")
        text, matches = re.subn(re.escape(anchor) + r".*?\\end\{equation\}",
                                lambda m: m[0] + "\n" + note, text, count=1, flags=re.S)
        assert matches == 1
        text = text.replace("es no positiva", "no es positiva")
        for old in (r"w_{\rm out}", r"w_{\rm ext}"):
            text = text.replace(old, r"w_{\mathrm{ext}}" if spanish else r"w_{\mathrm{out}}")
    if key == "inertia" and spanish:
        text = text.replace(r"\text{ if }", r"\text{ si }")
    if key == "main" and not spanish:
        text = text.replace("c5 duplicado &", r"Duplicated $C_5$ &")
    if key == "main":
        pattern = r"(\\begin\{lemma\}\\label\{l:continuity\}\s*)(.*?)(\\end\{lemma\}\s*\\begin\{proof\}\s*)(.*?)(\\end\{proof\})"
        statement = (r"La función $\beta$ es $1/4$-Lipschitz en norma $\ell^1$ sobre el símplex cerrado de capacidades. En toda mitad minimizante se cumple $(Af)_u\le(Af)_v$ si $f_u>0$, $f_v<w_v$ y $u\ne v$."
                     if spanish else r"On the closed capacity simplex $\beta$ is $1/4$-Lipschitz in $\ell^1$. At a minimizing half, $(Af)_u\le(Af)_v$ whenever $f_u>0$, $f_v<w_v$ and $u\ne v$.")
        proof = (r"Trunquemos una mitad óptima en las nuevas capacidades $w'$. La masa perdida es a lo sumo $\sum_i(w_i-w'_i)_+=\|w-w'\|_1/2$. Repongámosla en proporción a las capacidades aún libres. Al truncar baja el coste, y durante la reposición cada campo local está acotado por la masa total, a lo sumo $1/2$. Intercambiando los pesos se obtiene la constante anunciada. El traslado de masa de $u$ a $v$ tiene derivada inicial $(Af)_v-(Af)_u$, que en un mínimo debe ser no negativa."
                 if spanish else r"Clip an optimal half at the new capacities $w'$. The lost mass is at most $\sum_i(w_i-w'_i)_+=\|w-w'\|_1/2$. Restore it in proportion to the unused capacities. Clipping decreases the energy, and during restoration each local field is bounded by the total mass, at most $1/2$. Interchanging the weights gives the asserted constant. The initial derivative for a transfer from $u$ to $v$ is $(Af)_v-(Af)_u$, which is nonnegative at a minimum.")
        statement += (" Cada mitad óptima es combinación convexa de mitades óptimas con a lo sumo un sitio parcialmente ocupado."
                      if spanish else " Every optimal half is a convex combination of optimal halves with at most one partially occupied site.")
        proof += (r" Entre dos sitios parciales cabe trasladar masa en ambos sentidos, luego los campos coinciden. El término cuadrático $-A_{uv}t^2$ obliga entonces a que $u$ y $v$ sean no adyacentes. La energía es constante en el segmento admisible. Sus extremos tienen menos sitios parciales y su combinación convexa recupera la mitad inicial, lo que permite concluir por inducción."
                  if spanish else r" At two partial sites either transfer is feasible, so the fields agree. The quadratic term $-A_{uv}t^2$ then forces the sites to be nonadjacent. Energy is constant along the feasible segment. Both endpoints have fewer partial sites and their convex combination recovers the original half, giving the claim by induction.")
        text, count = re.subn(pattern,lambda m:m[1]+statement+"\n"+m[3]+proof+"\n"+m[5],text,flags=re.S)
        assert count == 1
        cut_note = (Path(__file__).resolve().parents[1]/"text/main_cut_identity.dual").read_text(encoding="utf-8")
        note = next(line[3:] for line in cut_note.splitlines() if line.startswith(lang.upper()+" "))
        text = re.sub(r"(?m)^" + re.escape(note) + r"[ \t]*\n?", "", text)
        at = text.index(r"\end{proof}", text.index(r"\label{l:continuity}"))+len(r"\end{proof}")
        text = text[:at] + "\n" + note + text[at:]
    if key == "main":
        source = Path(__file__).resolve().parents[1] / "text/main_regional.dual"
        lines = (source.read_text(encoding="utf-8").rstrip()+"\n\n"+
                 source.with_name("main_heavy.dual").read_text(encoding="utf-8")).splitlines()
        regional = "\n".join(line[3:] if line[:3] in ("EN ", "ES ") else line
                             for line in lines if line[:3] != ("EN " if spanish else "ES "))
        target = re.search(r"(?m)^\\section\{[^\n]*\}\s*\\label\{sec:flags\}", text)
        assert target
        prior = re.search(r"(?m)^\\subsection\{[^\n]*\}\n\\label\{sec:trace-regions\}", text[:target.start()])
        start = prior.start() if prior else target.start()
        text = text[:start] + regional + "\n\n" + text[target.start():]
    if key == "main":
        source = Path(__file__).resolve().parents[1] / "text/main_smallcut.dual"
        fragment = "\n".join(line[3:] if line[:3] in ("EN ", "ES ") else line
                             for line in source.read_text(encoding="utf-8").splitlines()
                             if line[:3] != ("EN " if spanish else "ES ")).strip()
        before = r"\begin{proof}[" + ("Demostración del Teorema" if spanish else "Proof of Theorem") + r"~\ref{t:forest}]"
        if before not in text and spanish:
            before = re.search(r"\\begin\{proof\}\[[^\n]*\\ref\{t:forest\}[^\n]*\]",text)[0]
        begin = fragment.splitlines()[0][:45]
        if begin in text:
            text = text[:text.index(begin)] + text[text.index(before,text.index(begin)):]
        assert text.count(before)==1
        text = text.replace(before,fragment+"\n\n"+before)
    if key == "main":
        source = Path(__file__).resolve().parents[1] / "text/main_colored.dual"
        fragment = "\n".join(line[3:] if line[:3] in ("EN ", "ES ") else line
                             for line in source.read_text(encoding="utf-8").splitlines()
                             if line[:3] != ("EN " if spanish else "ES ")).strip()
        first = "El coeficiente de la compra centrada" if spanish else "The coefficient in the centered purchase"
        anchor = "La marginal común comprende" if spanish else "There are 1,031 unlabelled six-site"
        at = text.index(anchor)
        previous = text.find(first, 0, at)
        text = text[:previous if previous >= 0 else at] + fragment + "\n\n" + text[at:]
    if key == "rigidity":
        source = Path(__file__).resolve().parents[1] / "text/rigidity_third.dual"
        fragment = "\n".join(line[3:] if line[:3] in ("EN ", "ES ") else line
                             for line in source.read_text(encoding="utf-8").splitlines()
                             if line[:3] != ("EN " if spanish else "ES ")).strip()
        chapter = re.search(r"(?m)^\\section\{[^\n]*\}\s*\\label\{r:secdefects\}",text)
        if chapter is None:
            pos = text.index(r"\label{r:defects}")
            at = text.rfind(r"\section{",0,pos)
        else:
            at = chapter.start()
        begin = fragment.splitlines()[0][:45]
        start = text.index(begin) if begin in text else at
        text = text[:start] + fragment + "\n\n" + text[at:]
    if key == "main":
        source = Path(__file__).resolve().parents[1] / "text/main_flag_comparison.dual"
        fragment = "\n".join(line[3:] if line[:3] in ("EN ", "ES ") else line
                             for line in source.read_text(encoding="utf-8").splitlines()
                             if line[:3] != ("EN " if spanish else "ES ")).strip()
        chapter = re.search(r"(?m)^\\section\{[^\n]*\}\s*\\label\{sec:spectral\}",text)
        assert chapter
        first = fragment.splitlines()[0][:48]
        start = text.index(first) if first in text else chapter.start()
        text = text[:start] + fragment + "\n\n" + text[chapter.start():]
    if key in ("main","inertia"):
        source = "main_mode.dual" if key=="main" else "inertia_hall.dual"
        fragment = (Path(__file__).resolve().parents[1]/"text"/source).read_text(encoding="utf-8")
        fragment = "\n\n".join(line[3:] for line in fragment.splitlines() if line.startswith(lang.upper()+" "))
        anchor = (r"\subsection{Saturación en una componente de masa pequeña}" if spanish else
                  r"\subsection{Saturation on a component of small mass}") if key=="main" else r"\begin{prop}\label{i:width}"
        at=text.index(anchor)
        first=fragment.splitlines()[0][:55]
        start=text.index(first) if first in text else at
        text=text[:start]+fragment+"\n\n"+text[at:]
    if key == "main":
        source = Path(__file__).resolve().parents[1] / "text/main_signatures.dual"
        fragment = "\n\n".join(line[3:] for line in source.read_text(encoding="utf-8").splitlines()
                               if line.startswith(lang.upper()+" "))
        first = fragment.split(".",1)[0]
        anchor = r"\section{" + ("La relajación esférica del laplaciano sin signo" if spanish else "The spherical signless relaxation") + "}"
        end = text.index(anchor)
        previous = text.find(first,0,end)
        text = text[:previous if previous>=0 else end] + fragment + "\n\n" + text[end:]
    script = Path(__file__).resolve().parents[1] / "text/formal_extension.dual"
    section = script.read_text(encoding="utf-8").split("@@"+key+"\n",1)[1].split("@@",1)[0]
    paragraph = "\n\n".join(line[3:] for line in section.splitlines() if line.startswith(lang.upper()+" "))
    if key == "main":
        import json
        counts = json.loads((script.parents[1]/"build/forest-joint-coverage.json").read_bytes())
        for name,field in (("JOINT","replayed"),("DEGREE","degree_intervals"),("ENERGY","energy_intervals"),("TOTAL","total_distinct")):
            number = format(counts[field],",d")
            paragraph = paragraph.replace("@"+name+"@",number.replace(",",".") if lang=="es" else number)
        upper = json.loads((script.parents[1]/"build/forest-upper-linked.json").read_bytes())["covered_upper"]
        count = format(upper,",d")
        paragraph = paragraph.replace("@UPPER@",count.replace(",",".") if spanish else count)
        root_proof=script.parents[1]/"lean_suite/receipts/Main_ForestArchiveEntire.json"
        instance=script.parents[1]/"build/forest-universal-instance.json"
        if instance.is_file():
            from hashlib import sha256
            record=json.loads(root_proof.read_bytes())
            proof=json.loads(instance.read_bytes())
            clean=instance.parent/"forest-archive-replay/Main_ForestArchiveEntire.reproduced.json"
            assert proof["object"]==record["olean"] and proof["receipt"]==sha256(root_proof.read_bytes()).hexdigest()
            assert proof["clean_receipt"]==sha256(clean.read_bytes()).hexdigest() and json.loads(clean.read_bytes())["olean"]==record["olean"]
            assert proof["threshold"]=="49/2000-2^-7000000" and (proof["covered_lower"],proof["covered_upper"])==(189,98886)
            source=root_proof.parents[1]/"Main_ForestArchiveEntire.lean"
            assert upper==98886 and counts["total_distinct"]==99075
            assert sha256(source.read_bytes()).hexdigest()==record["source"] and sha256(source.with_suffix(".olean").read_bytes()).hexdigest()==record["olean"]
            assert "Historical.Entire.universal'" in record["output"]
            status=("La prueba formal aplica esta cobertura al umbral desplazado en el símplex cerrado." if spanish else
                    "The formal proof applies this cover at the displaced threshold on the closed simplex.")
        elif counts["total_distinct"]==99075:
            status=("Cada hoja tiene así una desigualdad física certificada. La aplicación formal del recubrimiento conjunto al símplex cerrado sigue pendiente." if spanish else
                    "Every leaf therefore has a certified physical inequality. The joint application of these inequalities on the closed simplex still awaits formal assembly.")
        else:
            status=("Las hojas pendientes de enlace formal cuentan con una verificación racional." if spanish else "The leaves awaiting formal linkage have an exact rational replay.")
        paragraph=paragraph.replace("@FORESTSTATUS@",status)
        scan = json.loads((script.parents[1]/"build/forest-joint-scan.json").read_bytes())
        for name,field in (("PASS","passed"),("SCAN","inspected")):
            number = format(scan[field],",d")
            paragraph = paragraph.replace("@"+name+"@",number.replace(",",".") if lang=="es" else number)
    if key == "inertia":
        proof = (Path(__file__).resolve().parents[1] / "text/balance_proof.dual").read_text(encoding="utf-8")
        proof = next(line[3:] for line in proof.splitlines() if line.startswith(lang.upper()+" "))
        law = (Path(__file__).resolve().parents[1] / "text/balanced_law.dual").read_text(encoding="utf-8")
        proof += "\n\n" + "\n\n".join(line[3:] for line in law.splitlines() if line.startswith(lang.upper()+" "))
        pattern = r"(\\label\{i:balance\}.*?\\end\{theorem\}\s*\\begin\{proof\}\s*)(.*?)(\\end\{proof\})"
        text, count = re.subn(pattern, lambda m:m[1]+proof+"\n"+m[3],text,flags=re.S)
        assert count == 1
    header = r"\subsection*{" + ("Verificación formal" if spanish else "Formal verification") + "}"
    old = {"main":("The formal development","Para el símplex real"),"cayley":("Lean verifies the variational","La comprobación en Lean"),
           "inertia":("The formal proofs cover","La formalización incluye"),"rigidity":("For the scalar inequality","La desigualdad escalar se ha verificado")}[key][spanish]
    anchor = r"\bibliographystyle{amsplain}"
    if header in text:
        assert text.count(header)==1 and text.count(anchor)==1
        a=text.index(header);b=text.index(anchor,a)
        body=text[a+len(header):b]
        assert not re.search(r"\\(?:section|subsection|begin|end)\b",body),(key,lang)
        text=text[:a]+text[b:]
    text = re.sub(r"(?m)^"+re.escape(old)+r"[^\n]*\n+(?="+re.escape(anchor)+")","",text)
    if key == "inertia":
        source = Path(__file__).resolve().parents[1] / "text/inertia_star.dual"
        star = next(line[3:] for line in source.read_text(encoding="utf-8").splitlines() if line.startswith(lang.upper()+" "))
        first_words = star.split(",", 1)[0]
        text = re.sub(r"(?m)^"+re.escape(first_words)+r",[^\n]*\n+", "", text)
        text = text.replace(anchor,star+"\n\n"+anchor)
    text = text.replace(anchor,header+"\n"+paragraph+"\n\n"+anchor)
    if key=="main":
        old = (r"En el extremo derecho se llega hasta $x\ge4339/10000$, con $\beta<488999/20000000$." if spanish else
               r"The estimate on the right extends to $x\ge4339/10000$ and gives $\beta<488999/20000000$.")
        precise = (r"Si las masas de las orillas menores de todos los cortes mínimos pertenecen a $(3/8,23/50)$ y al menos una alcanza $4339/10000$, se obtiene el margen más fino $\beta<488999/20000000$." if spanish else
                   r"If the smaller-shore mass of every minimum cut lies in $(3/8,23/50)$ and at least one such mass is at least $4339/10000$, the sharper estimate is $\beta<488999/20000000$.")
        text=text.replace(old,precise)
        old_scope=("La interpretación de esas inclusiones para autoespacios reales usa el argumento espectral escrito. Son asimismo externos la ley angular del redondeo por hiperplanos y el recorrido independiente, en aritmética racional, del bosque de cortes." if spanish else
                   "Interpreting the certified intervals as statements about real eigenspaces uses the written spectral argument. Similarly the angular law in hyperplane rounding is external, and the large cutting-plane forest is independently replayed in rational arithmetic.")
        scope=(r"Lean deduce de los intervalos las afirmaciones sobre los modos reales y los costes de las mitades construidas. El lema general de proyección con una base propia declara esa base como hipótesis. La ley angular del redondeo por hiperplanos es una entrada externa. Las dos raíces del bosque de cortes se verificaron en Lean al umbral desplazado y se recorrieron también con aritmética racional independiente." if spanish else
               r"Lean derives the real spectral enclosures and the costs of the resulting halves from these checks. The general projection lemma formulated in an eigenbasis takes that basis as a hypothesis. Hyperplane rounding uses the external angular law. Both roots of the cutting-plane forest were checked in Lean at the shifted threshold and independently replayed in rational arithmetic.")
        text=text.replace(old_scope,scope)
    if key=="cayley":
        sentence = ("Una representación monomial proporciona un signo" if spanish else
                    "A monomial model of a least representation supplies a sign function")
        positive = ("Si el grado es positivo, una representación monomial proporciona un signo" if spanish else
                    "For positive degree, a monomial model of a least representation supplies a sign function")
        text=text.replace(sentence,positive)
    if key=="rigidity":
        if spanish:
            text=text.replace(r"La ausencia de triángulos significa $t(K_3,W)=0$.",r"Suponemos en todo el artículo que el grafón es libre de triángulos, es decir, que $t(K_3,W)=0$.")
            text=text.replace(r"En un grafón escalonado de masas $w_i$",r"En el grafón escalonado asociado a un grafo simple finito con masas $w_i$")
        else:
            text=text.replace(r"Triangle-freeness means $t(K_3,W)=0$.",r"Throughout we assume that $W$ is triangle-free, so $t(K_3,W)=0$.")
            text=text.replace(r"In a step graphon with part masses $w_i$",r"For the step graphon of a finite simple graph with part masses $w_i$")
    return text

if __name__ == "__main__":
    from assemble import DOCS
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--only",choices=DOCS)
    args=parser.parse_args()
    suite = Path(__file__).resolve().parents[1]
    for key, rel in DOCS.items():
        if args.only and key!=args.only: continue
        for lang in ("en", "es"):
            path = suite / rel / lang / f"{key}_{lang}.tex"
            original = path.read_text(encoding="utf-8")
            new = polished(key, lang, original)
            if new != original:
                path.write_text(new, encoding="utf-8")
