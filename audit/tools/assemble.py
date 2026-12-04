from pathlib import Path
import json,re,shutil,csv
from fractions import Fraction
from census import OUT,ROOT,SP,V1,read,sha
DOCS={"main":"main_paper","cayley":"companions/companion_01_cayley","rigidity":"companions/companion_02_rigidity","inertia":"companions/companion_03_inertia_structure"}
TITLES={
"cayley":("Exact Spectral Bisection and Sparse Halves in Central Cayley Graphs","Bisecciones espectrales exactas y mitades dispersas en grafos de Cayley centrales"),
"rigidity":("Extremal Rigidity and Stability for Sparse Halves in Triangle-Free Graphons","Rigidez extremal y estabilidad de las mitades dispersas en grafones sin triángulos"),
"inertia":("Spectral Inertia, Linear Balance, and Structural Restrictions on Minimal Counterexamples","Inercia espectral, equilibrio lineal y restricciones estructurales de los contraejemplos mínimos")}
CAPS={
"cayley":("Four consecutive positive phases on the octagon. The two odd frequency pairs lie in conjugate eigenspaces.","Cuatro fases positivas consecutivas en el octógono. Los dos pares de frecuencias impares corresponden a autoespacios conjugados."),
"rigidity":("One parity class of the three-dimensional cube. Each marked pattern has original mass one tenth in the Petersen case.","Una clase de paridad del cubo tridimensional. Cada patrón marcado pesa un décimo en la descomposición que da Petersen."),
"inertia":("The three induced extensions of a pentagon used for Schur elimination. The marked vertices lie outside the original cycle.","Las tres extensiones inducidas del pentágono en la eliminación de Schur. Los vértices destacados son exteriores al ciclo.")}
def dual(name,lang):
    return "\n".join(l[3:] if l.startswith(lang.upper()+" ") else l for l in (OUT/"text"/(name+".dual")).read_text(encoding="utf-8").splitlines() if not (l[:3] in ("EN ","ES ") and not l.startswith(lang.upper()+" ")))
def prepare(key,lang):
    j=int(lang=="es");folder=OUT/DOCS[key]/lang;folder.mkdir(parents=True,exist_ok=True)
    (folder/"figures").mkdir(exist_ok=True)
    old=(V1/lang/f"erdos128_{lang}.tex").read_text(encoding="utf-8")
    note=[l for l in old.splitlines() if l.startswith("% ") and not l.startswith("% \\")][-2:]
    if key!="main":
        short={"cayley":("Spectral bisections","Bisecciones espectrales"),"rigidity":("Rigidity of sparse halves","Rigidez de las mitades dispersas"),"inertia":("Inertia and minimum supports","Inercia y soportes mínimos")}[key][j]
        s=old[:old.index(r"\title[")]+r"\title["+short+"]{"+TITLES[key][j]+"}\n"+old[old.index(r"\author{"):old.index(r"\keywords{")]
        s+=r"\keywords{"+({"cayley":["Cayley graph, bisection, monomial representation","Grafo de Cayley, bisección, representación monomial"],"rigidity":["Graphon, triangle-free graph, independence, stability","Grafón, grafo sin triángulos, independencia, estabilidad"],"inertia":["Adjacency inertia, physical half, treewidth","Inercia de adyacencia, mitad física, anchura arbórea"]}[key][j])+"}\n\\begin{document}\n"+dual(key,lang)
        declaration=("The certificate searches and preparation of verification code and text used computational and AI-assisted tools. Finite checks are identified separately from the analytic arguments.","En las búsquedas de certificados y en la preparación del código de verificación y del texto se emplearon herramientas computacionales y de asistencia por inteligencia artificial. Las comprobaciones finitas se distinguen de los argumentos analíticos.")[j]
        s=s.replace("NOTE",declaration+"\n"+"\n".join(note)).replace("FIGURE",r"\begin{figure}[htbp]\centering\includegraphics[width=.94\linewidth]{figures/construction.pdf}\caption{"+CAPS[key][j]+r"}\label{fig:construction}\end{figure}")
        s+="\n"+dual(key+"_extra",lang)
        if key=="cayley":
            s+="\n"+dual("cayley_certificate",lang)
            s=s.replace(r"$Q_8=\{\pm1,\pm i,\pm j,\pm k\}$",r"$Q_8$")
        if key=="inertia":
            s=s.replace(r"$(5,9),(5,74),(9,84),(64,74),(64,84),(69,73),(69,74),(73,84)$",r"$(5,9)$, $(5,74)$, $(9,84)$, $(64,74)$, $(64,84)$, $(69,73)$, $(69,74)$, $(73,84)$")
            anc=folder/"anc";anc.mkdir(exist_ok=True)
            source=ROOT/".aporithm/research/CONTINUO_GLOBAL_20261113"
            blocks=read(source/"C07_GENERAL_VERIFICADOR_INDEPENDIENTE.json")["blocks"]
            masks={name:blocks[k] for name,k in (("pendant","H6"),("two-step","H7a"),("missing-interface","H7b"))}
            shore=read(source/"C05_VERIFICADOR_INDEPENDIENTE.json")
            for name,data in (("contact-tables",masks),("paired-shores",{k:shore[k] for k in ("counts","capacities","root_forms","guard_residuals","leaves")})):
                (anc/(name+".json")).write_text(json.dumps(data,separators=(",",":")),encoding="utf-8")
            small=read(ROOT/".aporithm/audits/T142_CADENA_INDEPENDIENTE_20261112/T_MODELO/CONTROL_EXACTO.json")
            tree,pin=next((k,h) for k,h in small["sha256"].items() if k.endswith("arbol_modelo_142.jsonl"))
            assert sha(ROOT/tree)==pin
            shutil.copyfile(ROOT/tree,anc/"twelve-site-tree.jsonl")
            anchor=r"\section{"+("From inertia to contacts with a pentagon" if not j else "De la inercia a los contactos con un pentágono")+"}"
            s=s.replace(anchor,("The ancillary files contain the twelve-site comparison tree, the paired-shore terminal rows, and the complete contact tables used below." if not j else "Los archivos anexos contienen el árbol de comparaciones de doce sitios, las filas terminales de las orillas emparejadas y las tablas de contactos que se utilizan a continuación.")+"\n"+anchor)
        if key=="rigidity":
            s=s.replace(r"\tfrac12\int W(x,y)f(x)f(y)\,dx\,dy,\qquad",r"\tfrac12\int W(x,y)f(x)f(y)\,dx\,dy,\]"+"\n"+r"\[")
            anchor=r"\section{"+("Vertex deletion around the pentagon" if not j else "Borrado de vértices alrededor del pentágono")+"}"
            s=s.replace(anchor,dual("rigidity_fibre",lang)+"\n"+anchor)
        s+="\n\\bibliographystyle{amsplain}\n\\bibliography{references}\n\\end{document}\n"
        s=s.replace(r"\begin{document}",r"\setlength{\textwidth}{28pc}\setlength{\textheight}{43pc}\linespread{1.08}\calclayout"+"\n"+r"\begin{document}")
    else:
        s=old
        abstract,theorems=dual("main_front",lang).split("@@THEOREMS")
        s=re.sub(r"\\begin\{abstract\}.*?\\end\{abstract\}",lambda _:abstract.strip(),s,count=1,flags=re.S)
        s=s.replace(r"\begin{center}\small\begin{tabular}",theorems+"\n"+r"\begin{center}\small\begin{tabular}",1).replace("19 remaining regions","16 remaining regions").replace("19 regiones pendientes","16 regiones pendientes")
        for marker,part in [(r"\label{sec:flags}","main_colored"),(r"\label{sec:mart}","main_window"),(r"\label{sec:sdp}","main_policy"),(r"\label{sec:lean}","main_sphere")]:
            where=s.rindex(r"\section{",0,s.index(marker))
            fragment=dual(part,lang)
            if part=="main_colored":
                fragment="\n\n".join(dual(name,lang) for name in ("main_colored_opening",part,"main_colored_closing"))
            s=s[:where]+fragment+"\n\n"+s[where:]
        start=s.index(r"\label{sec:lean}")+len(r"\label{sec:lean}");end=s.index(r"\appendix",start)
        s=s[:start]+"\n"+dual("formal",lang)+"\n"+s[end:]
        # Keep the original table as a historical baseline, followed by the new modules.
        tag=r"\bibliographystyle{amsplain}"
        lean=read(OUT/"build/source-census.json")["lean"]
        rows=[]
        names=[("AllScales","All scales","Todas las escalas"),("Arcsine","Arcsine moment","Momento del arcoseno"),("BalancedStar","Centered star","Estrella centrada"),("CenteredGram","Centered Gram","Gram centrado"),("CloneReduction","Reduction to twins","Reducción por gemelos"),("Elliptope","Elliptope variation","Variación del eliptopo"),("Extremum","Simplex extremum","Extremo en el símplex"),("FirstSaturation","First saturation","Primera saturación"),("GluingHalfCross","Residual complement","Complemento residual"),("IntervalSound","Interval bounds","Cotas por intervalos"),("MomentRegime","Cubic regime","Régimen cúbico"),("MTFData","Eighteen-site data","Datos de dieciocho sitios"),("MTFProfile","Equitable classes","Clases equitativas"),("RepairData","Repair data","Datos de reparación"),("Repairs","Physical repairs","Reparaciones físicas"),("SphericalTransfer","Spherical criterion","Criterio esférico"),("VariationalBarrier","Variational obstruction","Obstrucción variacional"),("Window","Density interval","Intervalo de densidad"),("WindowCheck","Control witnesses","Testigos de control"),("Bipartite","Bipartite bounds","Cotas bipartitas"),("BipartiteGram","Bipartite Gram","Gram bipartito"),("CenteredDual","Centered dual","Dual centrado"),("Clones","Independent clones","Clones independientes"),("CompactRay","Compact Rayleigh minimum","Mínimo de Rayleigh compacto"),("Density","Density estimates","Estimaciones de densidad"),("DensityRounding","Cut lottery","Sorteo de corte"),("Graph","Weighted signless graph","Grafo ponderado sin signo"),("H1Barrier","Single-step barrier","Barrera de un paso"),("H1Replay","Single-step evaluation","Evaluación de un paso"),("Hub","Connected lobe","Lóbulo conexo"),("IterBarrier","Double-saturation barrier","Barrera de dos saturaciones"),("IterCheck","Two-step intervals","Intervalos de dos pasos"),("LobeCheck","Lobe intervals","Intervalos del lóbulo"),("PhysicalCut","Physical cuts","Cortes físicos"),("Polygon","Polygon closure","Cierre poligonal"),("RawMode","Raw spectral mode","Modo espectral inicial"),("RepairedBarrier","Repaired dichotomy","Dicotomía reparada"),("RepairedCheck","Repaired-shore intervals","Intervalos de orilla reparada"),("SixDecoys","Disjoint components","Componentes disjuntas"),("SphereContinuity","Spherical continuity","Continuidad esférica"),("WeightedCut","Weighted cut transfer","Transferencia de cortes")]
        names={k:(en,es)[j] for k,en,es in names}
        for k,r in lean.items():
            if k.startswith(("R3_","R4_")):
                rows.append(names[k[3:]]+" & "+("N" if r["native"] else "S" if r["axioms"] else "0")+r"\\")
        s=s.replace(tag,("\nAdditional modules and reported dependencies." if not j else "\nMódulos adicionales y dependencias declaradas.")+"\n"+r"\begin{longtable}{lr}\toprule "+("Mathematical content" if not j else "Contenido matemático")+r" & Ax.\\\midrule\endhead"+"\n"+"\n".join(rows)+"\n"+r"\bottomrule\end{longtable}"+"\n"+tag)
        # New captions relate the reproduced baseline directly to the later evidence.
        captions=[
          ("Universal, regional and conjectural thresholds, with the two density endpoints from the cut theorem.","Umbrales universales, regionales y conjeturales, con los dos extremos de densidad del teorema de corte."),
          ("Original frontier and its projection after the first reductions (upper panel). The last stage leaves sixteen origins, with the leaf counts below.","Frontera inicial y proyección tras las primeras reducciones (arriba). La última etapa deja dieciséis orígenes, con los números de hojas indicados abajo."),
          ("Half energies and certified payments on the fixed density window. The separate perturbation illustrates the loss of the repaired criterion.","Energías de la mitad y costes certificados en la franja fija. La perturbación separada ilustra la pérdida del criterio reparado."),
          ("Control-bank comparison (upper panel), universal spherical ceilings under the respective inputs, and certified hybrid obstructions.","Comparación sobre los controles (arriba), techos esféricos universales bajo las hipótesis respectivas y obstrucciones certificadas de las políticas híbridas.")]
        it=iter(captions)
        s=re.sub(r"(\\includegraphics\[[^\]]+\]\{figures/[^}]+\}\\caption\{).*?(\}\\label\{fig:)",lambda m:m[1]+next(it)[j]+"\n"+m[2],s,flags=re.S)
        s=s.replace(r"\includegraphics[width=\linewidth]{figures/fig2",r"\includegraphics[width=.94\linewidth]{figures/fig2").replace("On three remaining leaves","On three leaves of the preceding frontier").replace("En tres hojas pendientes","En tres hojas de la frontera anterior")
        s=s.replace("monocromatic","monochromatic").replace("remaining graph, MTF18","graph left by those two criteria, MTF18")
        s=s.replace("The latest refinement leaves 4,075 leaves","Subsequent exclusions left 4,075 leaves").replace("Tras los últimos refinamientos quedan 4.075 hojas","Las exclusiones siguientes dejaron 4.075 hojas").replace("and finally to 19","and then to 19").replace("y finalmente a 19","y a continuación a 19")
        transition=("The residual complement gives $8639/364500$ on the last fixed control and brings the coverage to $42/42$. On a perturbation of that graph the best repaired one-mode payment is $4306971/164738000$, whereas a freely chosen quota costs $1224/82369$.","Con el complemento residual se obtiene $8639/364500$ en el último control fijo y la cobertura alcanza $42/42$. En una perturbación del mismo grafo, el mejor pago unimodal reparado vale $4306971/164738000$, mientras que una cuota elegida libremente cuesta $1224/82369$.")[j]
        s=s.replace(r"\begin{center}\small\begin{tabular}",transition+"\n"+r"\begin{center}\small\begin{tabular}",1)
        s=s.replace(r"\label{app:bank}",r"\label{app:bank}"+"\n"+("The columns below record the initial 70-control comparison. Updated window payments are in Figure~\\ref{fig:spectral_window} and the ancillary window table." if not j else "Las columnas recogen la comparación inicial de los 70 controles. La figura~\\ref{fig:spectral_window} y la tabla anexa de la franja incorporan los pagos actualizados.")+"\n")
        shutil.copytree(V1/lang/"anc",folder/"anc",dirs_exist_ok=True)
        for src,public in (("r3_window.json","window.json"),("r4_repair_cert.json","perturbed-shores.json"),("r4_hub_cert.json","connected-walks.json"),("r4_iter_cert.json","double-saturation.json")):
            data=read(SP/src)
            def public_data(value):
                if isinstance(value,dict):
                    return {k:public_data(v) for k,v in value.items() if k not in ("sources","source","file","path_to_file","sha256","aliases")}
                if isinstance(value,list):return [public_data(v) for v in value]
                return value
            (folder/"anc"/public).write_text(json.dumps(public_data(data),separators=(",",":")),encoding="utf-8")
    s=s.replace(r"\begin{proposition}",r"\begin{prop}").replace(r"\end{proposition}",r"\end{prop}")
    s=re.sub(r"\\begin\{proof\}\[\\textit\{(\\ref\{[^}]+\})\}\]",lambda m:r"\begin{proof}["+("Demostración del teorema" if j else "Proof of Theorem")+"~"+m[1]+"]",s)
    s=s.replace(r"\begin{document}",r"\setlength{\emergencystretch}{2.2em}"+"\n"+r"\begin{document}")
    if key=="cayley":
        anchor=r"\begin{lemma}\label{c:mono}"
        s=s.replace(anchor,("We give the two-group case of the classical monomiality argument \\cite[Section 8.5]{Serre}." if not j else "Recogemos para grupos de orden potencia de dos el argumento clásico de monomialidad \\cite[sección 8.5]{Serre}.")+"\n"+anchor)
    if key=="rigidity":
        anchor=r"\begin{cor}\label{r:window}"
        s=s.replace(anchor,("We use compactness of graphons and convergence of finite samples in cut distance \\cite{Lovasz}." if not j else "Usamos la compacidad de los grafones y la convergencia de las muestras finitas en distancia de corte \\cite{Lovasz}.")+"\n"+anchor)
    from editorial import polished
    (folder/(key+"_"+lang+".tex")).write_text(polished(key,lang,s),encoding="utf-8")
    bib=(V1/lang/"references.bib").read_text(encoding="utf-8")
    bib+=r"""
@book{Serre, author={Serre, Jean-Pierre}, title={Linear Representations of Finite Groups}, publisher={Springer}, series={Graduate Texts in Mathematics}, volume={42}, year={1977}, note={\url{https://doi.org/10.1007/978-1-4684-9458-7}}}
@book{Lovasz, author={Lov{\'a}sz, L{\'a}szl{\'o}}, title={Large Networks and Graph Limits}, publisher={American Mathematical Society}, series={Colloquium Publications}, volume={60}, year={2012}}
"""
    if key == "rigidity":
        bib += r"""@misc{StrongBT, author={{\L}uczak, Tomasz and Polcyn, Joanna and Reiher, Christian}, title={Strong {Brandt}--{Thomass{\'e}} theorems}, year={2024}, note={arXiv:2406.10745v1, \url{https://arxiv.org/abs/2406.10745v1}}}
@misc{RegularTables, author={Meringer, Markus}, title={Connected 4-regular graphs on 12 vertices with girth at least 4}, howpublished={University of Bayreuth, regular graph catalogue}, note={\url{https://www.mathe2.uni-bayreuth.de/markus/REGGRAPHS/12_4_4.html}}}
@article{VegaWeights, author={{\L}uczak, Tomasz and Polcyn, Joanna and Reiher, Christian}, title={{Andr{\'a}sfai} and {Vega} graphs in {Ramsey}--{Tur{\'a}n} theory}, journal={Journal of Graph Theory}, volume={98}, number={1}, pages={57--80}, year={2021}, note={\url{https://doi.org/10.1002/jgt.22682}}}
"""
    if key == "main":
        from catalogue_vega_degree import verify_and_export
        verify_and_export()
        from catalogue_literature import add_bibliography
        bib = add_bibliography(bib,lang)
    (folder/"references.bib").write_text(bib,encoding="utf-8")
if __name__=="__main__":
    for key in DOCS:
        for lang in ("en","es"):prepare(key,lang)

