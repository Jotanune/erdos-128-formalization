"""Frozen source notes and bilingual bibliography for the December literature cutoff."""
from hashlib import md5, sha256
from io import BytesIO
from zipfile import ZipFile
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
RECEIPT = ROOT / "build/catalogue-recent-publications.json"

def publications():
    results = json.loads(RECEIPT.read_bytes())
    eriksson, sonny = results["Eriksson2026"], results["Sonny2026"]
    actual = sha256((ROOT/"build/catalogue-eriksson-v1.pdf").read_bytes()).hexdigest()
    assert actual == eriksson["pdf_sha256"] == "f923b77a834bd25ec40a581513c2b951807d3c6f418bb4402ee18588ca461913"
    assert (eriksson["date"],eriksson["author"],eriksson["fractions"]) == ("2026-12-03","Lluis Eriksson",["259/10000","251/10000"])
    assert eriksson["commit"] == "d13f1f25713df7509a71b565e3f5d40d3847714b"
    assert (sonny["doi"],sonny["date"],sonny["author"],sonny["fractions"]) == ("10.5281/zenodo.24632351","2026-11-28","Sonny",["253/10000"])
    def read_pinned(name, expected):
        blob = (ROOT / "build" / name).read_bytes()
        assert sha256(blob).hexdigest() == expected
        return blob
    zenodo = json.loads(read_pinned("catalogue-sonny-zenodo.json",sonny["zenodo_metadata_sha256"]))
    dc = json.loads(read_pinned("catalogue-sonny-datacite.json",sonny["datacite_metadata_sha256"]))["data"]["attributes"]
    assert dc["doi"] == zenodo["doi"] == sonny["doi"]
    assert dc["titles"][0]["title"] == zenodo["metadata"]["title"] == sonny["title"]
    assert dc["creators"][0]["name"] == zenodo["metadata"]["creators"][0]["name"] == sonny["author"]
    assert zenodo["metadata"]["publication_date"] == sonny["date"]
    assert any(d["dateType"] == "Issued" and d["date"] == sonny["date"] for d in dc["dates"])
    blob = read_pinned("catalogue-sonny-v1.zip",sonny["zip_sha256"])
    entry, = zenodo["files"]
    assert len(blob) == entry["size"] == sonny["zip_bytes"]
    assert entry["checksum"] == "md5:" + md5(blob).hexdigest() == "md5:" + sonny["zip_md5_zenodo"]
    with ZipFile(BytesIO(blob)) as archive:
        manuscript = archive.read(sonny["manuscript_member"])
    assert sha256(manuscript).hexdigest() == sonny["manuscript_sha256"]
    statement, = [l for l in manuscript.decode().splitlines() if l.startswith("**Theorem 1 ")]
    assert r"on $n \ge 0$" in statement and r"$\lfloor n/2 \rfloor$" in statement
    assert "253/10000" in statement and "finite triangle-free simple graph" in statement
    return results

def add_paragraph(text, lang):
    fragment = ROOT / "text/literature_update.dual"
    paragraph, = [l[3:] for l in fragment.read_text(encoding="utf-8").splitlines() if l.startswith(lang.upper()+" ")]
    anchor = r"\cite{Sarid,PublicCut}"
    lines = text.splitlines(keepends=True)
    # A previous edition of this same generated paragraph can be replaced
    # without changing any other paragraph, theorem or user-authored text.
    for j in reversed(range(len(lines))):
        if r"\cite{Sonny2026}" in lines[j] and r"\cite{Eriksson2026}" in lines[j]:
            if j and not lines[j-1].strip():
                del lines[j-1:j+1]
            else:
                del lines[j]
    positions = [j for j,line in enumerate(lines) if anchor in line]
    assert len(positions) == 1
    lines.insert(positions[0]+1,"\n"+paragraph+"\n")
    return "".join(lines)

def add_bibliography(bib, lang):
    records = publications()
    def entry(key):
        rec = records[key]
        title = rec["title"].replace("Erdős",r"Erd{\H{o}}s").replace("#",r"\#").replace("Lean","{Lean}").replace("Mathlib","{Mathlib}")
        if key == "Eriksson2026":
            name = "Eriksson, Lluis"
            details = ("Versión 1, 3 de diciembre de 2026" if lang=="es" else "Version 1, 3 December 2026")
            archive = "AIRR.SCIENCE"
            url = rec["url"]
        else:
            name = "{Sonny}"
            details = ("Depósito de 28 de noviembre de 2026" if lang=="es" else "Deposit of 28 November 2026")
            archive = "Zenodo"
            url = "https://doi.org/"+rec["doi"]
        return ("@misc{"+key+",\n  author={"+name+"},\n  title={"+title+"},\n  year={2026},\n  howpublished={"+archive+"},\n  note={"+details+r", \url{"+url+"}}\n}\n")
    # These are generated, multiline entries. Reject an unrecognized existing
    # entry to avoid introducing ambiguous or duplicate bibliography keys.
    for key in ("Sonny2026","Eriksson2026"):
        pattern=r"(?m)^@misc\{"+key+r",\n(?:(?:  [^\n]*)\n)*\}\n?"
        bib,n=re.subn(pattern,"",bib)
        assert n<=1 and not re.search(r"(?m)^@\w+\{"+key+r"\s*,",bib)
    vega="@article{VegaWeights, author={{\\L}uczak, Tomasz and Polcyn, Joanna and Reiher, Christian}, title={{Andr{\\'a}sfai} and {Vega} graphs in {Ramsey}--{Tur{\\'a}n} theory}, journal={Journal of Graph Theory}, volume={98}, number={1}, pages={57--80}, year={2021}, note={\\url{https://doi.org/10.1002/jgt.22682}}}"
    bib="\n".join(line for line in bib.splitlines() if line!=vega)
    assert "@article{VegaWeights," not in bib
    return bib.rstrip()+"\n\n"+vega+"\n\n"+entry("Sonny2026")+"\n"+entry("Eriksson2026")
