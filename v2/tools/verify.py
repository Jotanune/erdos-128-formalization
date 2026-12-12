"""Verify the frozen v2 release. Python 3.12, standard library only.
This command never runs a solver, downloads files or builds project objects.
See REPRODUCING.md for the two independent proof runs.
"""
from pathlib import Path, PurePosixPath
import argparse, hashlib, subprocess, re, json, os, sys, tarfile, zipfile, stat, tempfile

V2=Path(__file__).resolve().parents[1]
ROOT=V2.parent
ALLOWED={'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'}
def need(cond,msg):
    if not cond:
        raise RuntimeError(msg)
def read(p):
    def pairs(xs):
        a=dict(xs)
        need(len(a)==len(xs),'duplicate JSON member in '+str(p))
        return a
    return json.loads(p.read_bytes(),object_pairs_hook=pairs)

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def local(name):
    rel=PurePosixPath(name)
    need(str(rel)==name and not rel.is_absolute() and '..' not in rel.parts and
         not any(c in name for c in '\\:\0'),'bad relative name '+name)
    p=ROOT/rel
    need(p.resolve().is_relative_to(ROOT) and not p.is_symlink(),name)
    return p
def verify(ledger,base):
    need(ledger,base+' empty')
    for name,h in ledger.items():
        p=local(name)
        need(p.is_file() and sha(p)==h,'incorrect or missing '+name)
    print(base,len(ledger),'file hashes verified',flush=True)

def restore(src,expected):
    """Stream regular, name-pinned members only. No overwrite of different local files."""
    seen=set()
    def one(name,handle):
        need(name in expected and name not in seen,'unexpected member '+name)
        p=local(name)
        p.parent.mkdir(parents=True,exist_ok=True)
        seen.add(name)
        if p.exists():
            need(sha(p)==expected[name],'local copy differs '+name)
            need(hashlib.file_digest(handle,'sha256').hexdigest()==expected[name],name)
            return
        s=hashlib.sha256()
        with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as out:
            tmp=Path(out.name)
            while chunk:=handle.read(1024*1024):
                s.update(chunk)
                out.write(chunk)
        need(s.hexdigest()==expected[name] and not p.exists(),name)
        tmp.rename(p)
    if src.name.endswith('.zip'):
        with zipfile.ZipFile(src) as z:
            for i in z.infolist():
                need(not stat.S_ISLNK(i.external_attr>>16) and not i.is_dir(),i.filename)
                with z.open(i) as h:
                    one(i.filename,h)
    else:
        with tarfile.open(src,'r|gz') as t:
            for i in t:
                need(i.isfile(),i.name)
                with t.extractfile(i) as h:
                    one(i.name,h)
    need(seen==set(expected),'incomplete set of extracted files')

def receipts():
    a=V2/'reference'
    records=read(a/'closure.json')
    summary=read(a/'summary.json')
    need(summary['modules']==len(records) and len(records)>0,'module count')
    flags=read(a/'principal.json')
    raw=(a/'print-axioms.txt').read_text(encoding='utf-8')
    need(set(flags)==set(summary['roots_checked']),'principal claims')
    for k,item in flags.items():
        need(set(item['axioms'])<=ALLOWED and item['literal'] in raw and k in item['literal'],k)
    compiled={}
    external=set()
    full_data={}
    for name,note in records.items():
        p=V2/'formal'/'src'/Path(*name.split('.')).with_suffix('.lean')
        need(sha(p)==note['source'] and note['threads']==1 and note['exit']==0 and
             0<note['seconds']<=60 and len(note['object'])==64,name)
        code=p.read_text(encoding='utf-8-sig')
        need(not re.search(r'\b(sorryAx|admit|sorry)\b|^\s*(?:unsafe\s+)?axiom\s',code,re.M),name)
        imports=set(re.findall(r'^(?:public )?import +([\w.]+)',code,re.M))
        need(imports==set(note['dependencies']),name+' imports')
        n=len(re.findall(r'\bnative_decide\b',code))
        if n: compiled[name]=n
        for parent,h in note['dependencies'].items():
            if parent not in records:
                external.add(parent)
                need(h==summary['lean'] and parent.split('.')[0] in
                     ('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq'),parent)
            else: need(h==records[parent]['key'],(name,parent))
        body=[summary['lean'],note['source'],note['dependencies'],note['inputs']]
        key=hashlib.sha256(json.dumps(body,sort_keys=True).encode()).hexdigest()
        need(key==note['key'],name+' closure digest')
        for path,h in note['inputs'].items():
            need(full_data.setdefault(path,h)==h,path)
    need(read(a/'data.json')==full_data and len(full_data)==summary['attachments'],'proof data census')
    need(summary['compiled_direct_by_project_module']==compiled,'compiled calls')
    need(set(summary['full_graph_axioms'])<=ALLOWED|{'Lean.trustCompiler'},'axioms')
    need(set(records)=={'.'.join(f.relative_to(V2/'formal/src').with_suffix('').parts)
        for f in (V2/'formal/src').rglob('*.lean')},'unexpected proof source')
    need('L128.Bound23.original' in flags and 'L128.Bound23.finite_strict' in flags and
         'L128.Bound23.beta_lt' in flags and 'L128.Bound23.paid' in flags,'incomplete universal root')
    # Reconstruct the stated module domain, including the two separate projects.
    stack=list(summary['roots'])
    closed=set()
    while stack:
        m=stack.pop()
        if m not in closed:
            need(m in records,m+' unknown root')
            closed.add(m)
            stack.extend(k for k in records[m]['dependencies'] if k in records)
    need(closed==set(records) and len(closed)==3306 and len(full_data)==3333,'domain of combined project')
    need(records['Bound23.Final']['source']=='f022db0d057c387ee36094addf13059bcc0e06537a067229a7ca286de6646618',
         'terminal graph theorem source')
    need(len(flags)==78 and set(flags['L128.Bound23.original']['axioms'])==ALLOWED,'graph trust boundary')
    degree=read(V2/'third/inputs.json')['modules']
    finite=read(V2/'hex_extension/inputs.json')['modules']
    need(not degree.keys()&finite.keys() and len(degree)==601 and len(finite)==35,'degree sources')
    shared=set(records)&(degree.keys()|finite.keys())
    need(len(shared)==18 and all(records[m]['source']==(degree|finite)[m]['source']for m in shared),'shared imports')
    need(len({r['source']for table in (records,degree,finite)for r in table.values()})==3924,'union of sources')
    supplement=read(V2/'third-reference/principal.json')
    need(len(supplement)==449 and all(set(x['axioms'])<=ALLOWED-{'Lean.ofReduceBool'}
             and not x['direct_compiled_checks'] for x in supplement.values()),'degree principal closure')
    # Compare the human-readable reachability table with its source.
    lines=(V2/'COMPUTATION.md').read_text(encoding='utf-8').splitlines()
    rows=0
    for line in lines:
        if not line.startswith('| `'):continue
        row=[s.strip().replace(',','') for s in line.strip('|').split('|')]
        item=flags['L128.'+row[0].strip('`')]
        need([int(q)for q in row[1:]]==[len(item['local_modules']),item['local_proof_terms'],
                item['reachable_constants'],len(item['direct_compiled_checks'])],row[0]+' reachability table')
        rows+=1
    need(rows==14,'formal evidence table')
    print(len(records),'Lean modules,',len(full_data),'proof files,',len(flags),'principal declarations')
    print(flags['L128.Bound23.original']['literal'])
def papers():
    books=sorted((V2/'documents').glob('*/typesetting.json'))
    expected=set('bound fixed_mass third petersen_profile cut_height three_colours paths density eight'.split())
    need({p.parent.name for p in books}==expected,'article selection')
    index=read(V2/'articles.json')
    need(set(index)=={name+'_'+lang for name in expected for lang in ['en','es']},'citable items')
    for receipt in books:
        book=receipt.parent
        data=read(receipt)
        for k in ['counts','sections','structure','labels','refs']:
            need(data['en'][k]==data['es'][k],(book.name,k))
        for lang,d in data.items():
            f=book/lang
            job=book.name+'_'+lang
            item=index[job]
            need(item['language']==lang and item['author']=='Javier Núñez Gallego-Albertos' and
                 item['collection_doi']=='10.5281/zenodo.25121164' and item['pages']==d['pages'],job)
            need(len(item['files'])==3 and all(sha(V2/n)==h for n,h in item['files'].items()),job+' index')
            need(sha(f/(job+'.pdf'))==d['pdf'] and d['clean_archive_byte_match'],job)
            need(not (d['issues'] or d['bibtex_warnings'] or d['flags']) and d['max_width_pt']<=1.0,job)
            need((f/(job+'.tex')).read_text(encoding='utf-8').count(r"\author{Javier N\'u\~nez Gallego-Albertos}")==1,job)
            for name,h in d['inputs'].items(): need(sha(f/name)==h,(job,name))
            archive=f/(job+'_arxiv.tar.gz')
            need(sha(archive)==d['archive'] and archive.stat().st_size<15000000,job)
            with tarfile.open(archive,'r:gz') as t:
                names=set()
                for member in t:
                    n=member.name
                    need(n in d['inputs'] and n not in names and member.isfile(),n)
                    names.add(n)
                    with t.extractfile(member) as stream:
                        need(hashlib.file_digest(stream,'sha256').hexdigest()==d['inputs'][n],n)
                need(names==set(d['inputs'])-{'references.bib'},job)
    print(len(books),'paired manuscripts and',2*len(books),'source archives verified')
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--install',metavar='DIR',type=Path,help='folder containing the supplemental assets')
    a.add_argument('--full',action='store_true',help='check installed data, rational bundle and recorded build logs')
    a.add_argument('--crosswalk',action='store_true',help='compare proof words with the 13,008 exact summands')
    opt=a.parse_args()
    for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[k]='1'
    doc=read(V2/'MANIFEST.json')
    need(doc['version']=='2.0.0','version')
    verify(doc['sources'],'sources')
    for name,part in doc['supplements'].items():
        if opt.install:
            path=opt.install/name
            need(sha(path)==part['sha256'] and path.stat().st_size==part['bytes'],name)
            restore(path,part['files'])
        if opt.full or opt.install: verify(part['files'],name)
    receipts()
    papers()
    subprocess.run([sys.executable,'-I','-S','-B',str(V2/'third'/'verify.py')],check=True,timeout=300)
    subprocess.run([sys.executable,'-I','-S','-B',str(V2/'hex_extension'/'verify.py'),'--base',str(V2/'third')],check=True,timeout=300)
    if opt.full or opt.install:
        subprocess.run([sys.executable,'-I','-S','-B',str(V2/'tools'/'ledger.py')],check=True,timeout=600)
    if opt.crosswalk:
        subprocess.run([sys.executable,'-I','-S','-B',str(V2/'tools'/'crosswalk.py')],check=True,timeout=900)
    print('Release evidence checked. This run did not compile Lean or the papers.')
if __name__=='__main__':
    main()
