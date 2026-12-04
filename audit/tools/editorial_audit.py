"""Check the corrigenda against source TeX and actual deposit members."""
from collections import Counter
import json
from fractions import Fraction
from flag_mass_coefficients import product, triples
import hashlib
from pathlib import Path
import re
import tarfile
import zipfile
from pypdf import PdfReader
from assemble import DOCS
from census import OUT, dump, sha

EXPECTED = {"3197/10000": 6, "3197/20000": 3, "489/20000": 8, "489/5000": 1,
            "237201/10000000": 2, "464617/20000000": 2, "806898503/40000000000": 1,
            "56250000000004500000000000090": 1}
NUMBER = re.compile(r"(?<!\d)(?:(?:3197|489|237201|464617|806898503)/\d+|5625\d{15,})(?!\d)")
ANNEXES = {
    "rigidity": {"occurrence-tables.json","half-tetrahedra.json","second-patterns.json"},
    "main": {"physical-halves.json","site-laws.json","controls.csv","height-ledger.json","window.json","forest.zip",
             "double-saturation.json","perturbed-shores.json","connected-walks.json","mass-coefficients.json"},
    "inertia": {"twelve-site-tree.jsonl", "paired-shores.json", "contact-tables.json", "petersen-panels.json"}}

def editorial_audit(packages=True):
    result = {}
    for key, rel in DOCS.items():
        for lang in ("en", "es"):
            folder = OUT / rel / lang
            tex = (folder / f"{key}_{lang}.tex").read_text(encoding="utf-8")
            bib = (folder / "references.bib").read_text(encoding="utf-8")
            job = f"{key}_{lang}"
            row = result[job] = {}
            empty = re.findall(r"\\begin\{(?:theorem|prop|lemma|cor)\}(?:\\label\{[^}]+\})?\s*\\end\{",tex)
            assert not empty, (job,"empty numbered statement")
            if key=="rigidity":
                global_guard = ("Suponemos en todo el artículo que el grafón es libre de triángulos" if lang=="es" else
                                "Throughout we assume that $W$ is triangle-free")
                finite_graph = "asociado a un grafo simple finito" if lang=="es" else "step graphon of a finite simple graph"
                assert global_guard in tex and finite_graph in tex
                row["graphon_triangle_free_and_step_model"]=True
            if key=="cayley":
                abstract=tex.split(r"\begin{abstract}",1)[1].split(r"\end{abstract}",1)[0]
                guard="Si el grado es positivo" if lang=="es" else "For positive degree"
                assert guard in abstract,(job,"positive degree for the balanced sign witness")
                row["balanced_sign_requires_positive_degree"]=True
            if key=="main":
                guarded=next(s for s in tex.splitlines() if "488999/20000000" in s and ("surrounding cut regions" in s or "regiones contiguas" in s))
                guard="de todos los cortes mínimos pertenecen a" if lang=="es" else "mass of every minimum cut lies in"
                assert guard in guarded and "$(3/8,23/50)$" in guarded and "4339/10000" in guarded
                row["upper_mass_every_minimum_shore"]=True
            if key == "main":
                from census import V1
                source = (V1/lang/f"erdos128_{lang}.tex").read_text(encoding="utf-8")
                intro = next(s for s in source.splitlines() if s.startswith("Write $G=" if lang=="en" else "Sea $G="))
                shore = re.search(r"\\begin\{theorem\}\\label\{t:shore\}\s*(.*?)\s*\\end\{theorem\}",source,re.S)[1]
                identity = next(s[3:] for s in (OUT/"text/main_cut_identity.dual").read_text(encoding="utf-8").splitlines() if s.startswith(lang.upper()+" "))
                assert tex.count(intro)==tex.count(shore)==tex.count(identity)==1
                row["weighted_definition_and_recombination_verified"]=True
            if key in {"main","cayley"}:
                entry = bib.split("{BCLNV,",1)[1].split("\n}",1)[0]
                assert "arXiv:2204.00093v4 (9 September 2026)" in entry, job
            if key == "cayley":
                if lang == "en":
                    assert "The squares of both matrices are $-I$" in tex
                else:
                    assert r"la sustitución $\zeta_m\mapsto\zeta_m^j$ es un automorfismo de cuerpos" in tex
            if key == "inertia":
                archive = OUT.parent/"Investigacion_Posterior/AUDITORIA_CONSOLIDACION/interfaces_petersen.json"
                panel = folder/"anc/petersen-panels.json"
                assert sha(panel)==sha(archive)
                value = json.loads(panel.read_text(encoding="utf-8-sig"))
                assert (value["interfaces"],value["nodos"])==(5962,237009)
                assert value["maximo_del_minimo"]<=4 and value["max_filas_en_interfaz_ajustada"]<=240
                assert value["max_suma_minimos_fila"]<=252 and value["max_suma_mejor_mitad_libre"]<=240
                assert value["energia_en_empate_libre"]<=120 and Fraction(*value["cuota_libre_critica"])>=Fraction(1,6)
                assert (r"\text{ si }" if lang == "es" else r"\text{ if }") in tex
                page = PdfReader(folder / "figures/construction.pdf").pages[0]
                positions = []
                def locate(text, cm, tm, font, size):
                    if text.strip() == "6":
                        positions.append((float(tm[4]),float(tm[5]),float(size)))
                page.extract_text(visitor_text=locate)
                assert len(positions) == 2, positions
                clearance = float(page.mediabox.right) - max(x + s for x,_,s in positions)
                assert clearance >= 24, (job,clearance)
                row["right_label_clearance_pt"] = clearance
            if key == "rigidity":
                from third_catalogue import public_tables
                assert json.loads((folder/"anc/occurrence-tables.json").read_text(encoding="utf-8"))==json.loads(json.dumps(public_tables()))
                assert "anc/occurrence-tables.json" in tex and "anc/half-tetrahedra.json" in tex
                from third_tetrahedra import appendix
                assert json.loads((folder/"anc/half-tetrahedra.json").read_text(encoding="utf-8"))==appendix()
                assert "unordered" not in tex and tex.count(r"\sum_{\{s,t\}\in E(Q_3)}") == 2
                assert r"w_{\rm " not in tex
                assert tex.count(r"w_{\mathrm{" + ("ext" if lang == "es" else "out") + "}}") == 4
                if lang == "es":
                    assert r"La variación de $E_U-h\int b$ no es positiva" in tex
            if key == "main":
                values = json.loads((folder/"anc/mass-coefficients.json").read_text(encoding="utf-8"))
                assert len(values)==8 and [tuple(Fraction(v[k]) for k in ("center","cross","outside")) for v in values]==triples()
                for item,(z,k,d) in zip(values,triples()):
                    first = Fraction(0)
                    for bounds in item["intervals"]:
                        l,h=map(Fraction,bounds)
                        assert first==l<h<=Fraction(1,2)
                        first=h
                        a=(z-l,z-h)
                        b=(1-l,1-h)
                        c=(Fraction(1,2)-l,Fraction(1,2)-h)
                        m=(l,h)
                        assert all(k*x>=4*y for x,y in zip(product(a,a,b),product(m,m,c)))
                        assert all(d*x>=4*y for x,y in zip(product(a,a,b,b),product(m,m,c,c)))
                    assert first==Fraction(1,2)
                from control_halves_annex import checked as verify_physical_halves
                row["physical_half_certificates"]=verify_physical_halves()
                assert row["physical_half_certificates"]["exact"]==62 and row["physical_half_certificates"]["intervals"]==8
                assert ("1,944 labelled weighted graphs" if lang=="en" else "1.944 grafos ponderados etiquetados") in tex
                assert ("1,945 distinct weighted graphs" if lang=="en" else "1.945 grafos ponderados distintos") not in tex
                row["mass_comparison_intervals"]=sum(len(item["intervals"]) for item in values)
                hits = [(i, m[0]) for i,line in enumerate(tex.splitlines(),1) for m in NUMBER.finditer(line)]
                assert Counter(n for _,n in hits) == EXPECTED, (job,hits)
                row["fraction_source_lines"] = hits
                if lang == "en":
                    assert "c5 duplicado" not in tex and r"Duplicated $C_5$ &" in tex
            named = set(re.findall(r"anc/([a-z0-9._-]+)",tex))
            required = ANNEXES.get(key,set()) | named
            if required:
                assert required <= {p.name for p in (folder / "anc").iterdir()}
                row["ancillary_sha256"] = {name:sha(folder/"anc"/name) for name in sorted(required)}
            if key == "main":
                with zipfile.ZipFile(folder/"anc/forest.zip") as forest:
                    assert forest.testzip() is None
            if packages and lang == "en":
                path = folder / f"arxiv_{job}_source.tar.gz"
                assert path.stat().st_size < 15_000_000, job
                with tarfile.open(path) as archive:
                    for name in required:
                        member = archive.extractfile("anc/"+name)
                        assert hashlib.sha256(member.read()).hexdigest() == sha(folder/"anc"/name)
                row["archive_bytes"] = path.stat().st_size
    return result

if __name__ == "__main__":
    dump(OUT / "build/editorial-audit.json",editorial_audit())

