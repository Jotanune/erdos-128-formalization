"""Local and PR checks for the maintenance edition. Run from repository root."""
import hashlib, json, os, re, subprocess, sys, posixpath, html, datetime
from pathlib import Path
from urllib.parse import unquote, urlsplit
import yaml, jsonschema

def require(test, subject):
    if not test:
        raise ValueError(subject)

def files():
    data = subprocess.check_output(['git','ls-files','-z','--cached','--others','--exclude-standard'])
    return set(data.decode().split('\0'))-{''}

def citation():
    schema=Path('maintenance/schema.json').read_bytes()
    require(hashlib.sha1(b'blob '+str(len(schema)).encode()+b'\0'+schema).hexdigest()=='762194bec49e3299bb3acdaec7f24b7e93c602be','CFF schema')
    c=yaml.safe_load(Path('CITATION.cff').read_bytes())
    original=yaml.safe_load(subprocess.check_output(['git','show','d26e5a482204e59e8509d5843cd43778425c6415:CITATION.cff']))
    require('deposited v2.0.0 only' in c['message'] and dict(c,message=original['message'])==original,'deposited citation scope')
    c['date-released']=str(c['date-released'])
    jsonschema.Draft7Validator(json.loads(schema),format_checker=jsonschema.FormatChecker()).validate(c)
    require(c['authors']==[{'family-names':'Núñez Gallego-Albertos','given-names':'Javier'}] and
        (c['doi'],c['version'],c['date-released'])==('10.5281/zenodo.25121164','2.0.0','2026-12-12'),'citation metadata')

def links(names):
    targets=names|{p.as_posix() for n in names for p in Path(n).parents}
    broken=[]
    total=0
    for name in sorted(names):
        if not name.lower().endswith('.md'):continue
        for match in re.finditer(r'\[[^\]\n]*?\]\(([^()\n]*(?:\([^()\n]*\)[^()\n]*)*)\)',Path(name).read_text('utf-8-sig')):
            url=urlsplit(html.unescape(match[1]).strip())
            if url.scheme or url.netloc or not url.path:continue
            dest=posixpath.normpath(posixpath.join(posixpath.dirname(name),unquote(url.path)))
            total+=1
            if dest not in targets:broken.append((name,dest))
    print(total,'local file links;',len(broken),'missing')
    # Never exempt a changed document, a missing replacement or a new broken link.
    prior=json.loads(Path('maintenance/archive-links.json').read_bytes())
    published=json.loads(Path('PUBLICATION_MANIFEST.json').read_bytes())['files']
    for n,dest,possible in set(map(tuple,prior)):
        require(hashlib.sha256(Path(n).read_bytes()).hexdigest()==published[n]['sha256'],n)
        require(not possible or possible in targets,possible)
    require(sorted(broken)==sorted((n,u) for n,u,_ in prior), 'review archive-link delta '+str(set(broken)-{(n,u) for n,u,_ in prior})[:500])

def pairs():
    for book in Path('v2/documents').glob('*/typesetting.json'):
        d=book.parent
        for ext in ['references.bib']:
            def fields(lang):
                s=(d/lang/ext).read_text('utf-8')
                return sorted(re.findall(r'@\w+\s*\{[^,]+|https?://[^}\s]+|(?:author|year|doi)\s*=\s*\{(?:[^{}]|\{[^{}]*\})*\}',s))
            require(fields('en')==fields('es'),d)
        def keys(lang):
            f=(d/lang/(d.name+'_'+lang+'.tex')).read_text('utf-8')
            return sorted(x.strip() for s in re.findall(r'\\(?:no)?cite(?:\[[^\]]*\])?\{([^}]+)\}',f) for x in s.split(','))
        require(keys('en')==keys('es'),d.name+' citation mismatch')

if __name__=='__main__':
    subprocess.run([sys.executable,'-I','-S','-B','maintenance/edition.py'],check=True)
    subprocess.run([sys.executable,'-I','-S','-B','maintenance/history.py'],check=True)
    citation()
    base_ledger=json.loads(subprocess.check_output(['git','show','d26e5a482204e59e8509d5843cd43778425c6415:v2/articles.json']))
    for k,item in json.loads(Path('v2/articles.json').read_bytes()).items():
        if item['files']!=base_ledger[k]['files']:
            require((item['version'],item['base_version'],item['collection_doi_scope'])==
                    ('local-maintenance','2.0.0','base release only'),k)
        else:require(item==base_ledger[k],k)
    names=files()
    base='d26e5a482204e59e8509d5843cd43778425c6415'
    old=set(subprocess.check_output(['git','ls-tree','-r','--name-only','-z',base]).decode().split('\0'))
    review='maintenance/lake/Review.lean'
    require({n for n in names if n.lower().endswith('.lean')}=={n for n in old if n.lower().endswith('.lean')}|{review},'Lean source set changed')
    require(hashlib.sha256(Path(review).read_bytes()).hexdigest()=='645c97939f8a701a4de81cd1d2da20cd8aadac85191036c3235ad3ea78f41acc','unexpected inspection module')
    subprocess.run(['git','diff','--quiet',base,'--','*.lean',':(exclude)'+review],check=True)
    links(names)
    pairs()
    evidence=Path('maintenance/evidence')
    record=json.loads((evidence/'rational.json').read_bytes())
    require(record['exit']==0 and len(record['readers'])==34 and
            hashlib.sha256((evidence/'rational.txt').read_bytes()).hexdigest()==record['replay_sha256'],'replay receipt')
    for line in Path('v2/reference/print-axioms.txt').read_text('utf-8').splitlines():
        if line.startswith(tuple("'L128.Bound23."+k+"'" for k in ('original','finite_strict','finite_weak'))):
            require(line in (evidence/'lake-review.txt').read_text('utf-8'),'Lake log')
    subprocess.run([sys.executable,'-I','-S','-B','v2/tools/verify.py'],check=True)
    print('Document checks complete. No Lean compilation.')
