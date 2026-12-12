#!/usr/bin/env python3
"""Check both preprint source distributions without extracting or running code."""
import hashlib
import json
from pathlib import Path
import re
import sys
import tarfile

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def inspect(path,lang):
    with tarfile.open(path,'r:gz') as f:
        files={}
        for u in f.getmembers():
            if u.isdir():
                continue
            assert u.isfile()
            name=Path(u.name).as_posix()
            assert name not in files
            files[name]=f.extractfile(u).read()
    key='density_'+lang
    required={key+'.tex',key+'.bbl','anc/check_forms.py','anc/check_ordered.py',
              'anc/check_density.py','anc/separation.json','anc/density7751.json.gz'}
    assert set(files)==required
    tex=files[key+'.tex'].decode()
    flattened=tex.replace(r'\allowbreak{}','')
    for terminal in ('intensities','ordinary'):
        assert ('L128.Density.'+terminal) in flattened
    assert 'Lean.ofReduceBool' in flattened and '-1691855809724515200' in flattened
    bbl=files[key+'.bbl'].decode()
    pattern=r"\$.+?\$|\\begin\{equation\}.*?\\end\{equation\}|\\\[.*?\\\]"
    notation=re.findall(pattern,tex,re.S)
    assert len(notation)==448
    assert tex.count(r"\author{Javier N\'u\~nez Gallego-Albertos}")==1
    assert tex.count(r"\section{")==8
    refs=re.findall(r"\\(?:label|cite|ref|eqref)\{[^{}]+\}",tex)
    labels=re.findall(r"\\label\{([^{}]+)\}",tex)
    assert len(labels)==len(set(labels))==38
    assert set(re.findall(r"\\(?:eqref|ref)\{([^{}]+)\}",tex))<=set(labels)
    keys=re.findall(r"\\bibitem\{([^{}]+)\}",bbl)
    citations=set(t for q in re.findall(r"\\cite\{([^{}]+)\}",tex) for t in q.split(','))
    assert len(set(keys))==len(keys)==13 and citations==set(keys)
    proof=[p for p in re.findall(r"\\begin\{(\w+)\}",tex)
                  if p in {'lemma','theorem','proof','cor','prop'}]
    assert len(proof)==16
    report={'source':digest(tex.encode()),'tar':digest(path.read_bytes()),
            'anc':{n:digest(d) for n,d in files.items() if n.startswith('anc/')}}
    return (notation,refs,proof,keys,report['anc']),report

if len(sys.argv)!=3:
    raise SystemExit("usage: python -I -S -B check_editions.py EN_SOURCE.tar.gz ES_SOURCE.tar.gz")
A,a=inspect(Path(sys.argv[1]),'en')
B,b=inspect(Path(sys.argv[2]),'es')
assert A==B
print(json.dumps({'en':a,'es':b,'math_fragments':len(A[0]),'environments':A[2],
        'references':A[3]},indent=2,sort_keys=True))
