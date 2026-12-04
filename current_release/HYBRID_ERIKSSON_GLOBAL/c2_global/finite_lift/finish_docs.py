from pathlib import Path
import json
P=Path(__file__).resolve().parent
def edit(path, old, new):
    f=P/path
    s=f.read_text(encoding="utf-8")
    if old not in s:
        assert new in s, path
        return
    f.write_text(s.replace(old,new), encoding="utf-8")
edit("kernel_manifest.py",'allmods=list(dict.fromkeys(extra+stages+glued+gramm+["LedgerParts243","Integrated243"]))','ledger=json.loads((P/"ledger_modules.json").read_bytes())\n    allmods=list(dict.fromkeys(extra+stages+glued+gramm+ledger+["ExecutableCatalogue243","Integrated243"]))')
edit("kernel_manifest.py",'["Catalogue.represents","Catalogue.finite_certificate_243"','["Catalogue.represents","Catalogue.executableWitness","Catalogue.finite_certificate_executable","Catalogue.finite_certificate_243"')
edit("run_catalogue_finish.py",'["CataloguePassV8","Coverage243","LedgerParts243","Integrated243"]','["CataloguePassV8","Coverage243","ExecutableCatalogue243"]+json.loads((P/"ledger_modules.json").read_bytes())+["Integrated243"]')
edit("REPLAY.md","\x60python -B make_parts.py\x60 genera la identidad aritmética dentro del kernel.","\x60python -B make_parts.py\x60 y \x60python -B split_ledger.py\x60 generan los dos vectores racionales y los cinco bloques de verificación de sus 410 sumas.")
edit("REPLAY.md","\x60python -B run_catalogue_finish.py\x60 forma","\x60python -B make_executable.py\x60 genera el selector con permutación. \x60python -B run_catalogue_finish.py\x60 forma")
edit("CATALOGUE_AND_GRAMS.md","Borrador durante el ensamblaje del módulo final.\n\n","")
edit("CATALOGUE_AND_GRAMS.md","El caso inicial tiene cero vértices.","El caso inicial tiene cero vértices. Un selector ejecutable recibe los bits de adyacencia del grafo y devuelve tanto su índice como la permutación certificada que lo identifica. [Selector ejecutable](ExecutableCatalogue243.lean).")
for n in ["SearchBits.lean","SearchBits.log","SearchIndex.lean"]:
    (P/n).unlink(missing_ok=True)

