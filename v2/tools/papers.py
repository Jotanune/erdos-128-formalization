"""Independent typesetting, arXiv source packages, clean rebuild and collation.
Requires pdfTeX and BibTeX on PATH or in TEX_BIN. No shell escape."""
from pathlib import Path
import argparse, tempfile, subprocess, re, json, hashlib, os, gzip, tarfile, sys, shutil, datetime

def digest(f):
    with f.open('rb') as s: return hashlib.file_digest(s,'sha256').hexdigest()
def need(cond,msg):
    if not cond: raise ValueError(msg)
epoch=1797033600
env={**os.environ,'SOURCE_DATE_EPOCH':str(epoch),'FORCE_SOURCE_DATE':'1','TZ':'UTC',
     'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
if 'TEX_BIN' in env: env['PATH']=str(Path(env['TEX_BIN']).resolve())+os.pathsep+env['PATH']
def run(dir,cmd):
    r=subprocess.run(cmd,cwd=dir,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=140)
    if r.returncode:
        print(r.stdout[-1000:].decode(errors='replace'),dir)
        for f in dir.glob('*.log'):print(f.read_text(errors='replace')[-1700:])
        raise RuntimeError(cmd)
    return r.stdout.decode(errors='replace')
def check(dir,job):
    log=(dir/(job+'.log')).read_text(errors='replace')
    aux=(dir/(job+'.aux')).read_text(errors='replace')
    bad=re.findall(r'^.*(?:Error:|undefined|Rerun to get|multiply defined|Missing character|Overfull \\vbox|Token not allowed in a PDF string).*$',log,re.M)
    wide=[float(x) for x in re.findall(r'Overfull \\hbox \(([0-9.]+)pt',log)]
    if wide or bad: print(job,bad[:10],re.findall(r'Overfull \\hbox [^\n]+(?:\n[^ \n][^\n]*)?',log)[:10])
    pages=int(re.search(r'Output written on .+? \((\d+) pages?',log,re.S)[1])
    labels=re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}',aux)
    cites=re.findall(r'\\bibcite\{([^}]+)\}\{([^}]*)\}',aux)
    structure=re.findall(r'\\contentsline\s*\{(\w+)\}\s*\{\\numberline\s*\{([^}]+)',aux)
    return dict(pages=pages,issues=bad,max_width_pt=max([0]+wide),structure=structure,labels=labels,refs=cites)
def pack(dir,files,arc):
    with arc.open('wb') as stream,gzip.GzipFile(filename='',fileobj=stream,mode='wb',mtime=0) as z,tarfile.open(mode='w',fileobj=z,format=tarfile.USTAR_FORMAT) as t:
        for x in sorted(files):
            i=tarfile.TarInfo(x)
            i.size=(dir/x).stat().st_size
            i.mtime=epoch
            i.mode=0o644
            with (dir/x).open('rb') as f:t.addfile(i,f)
def main():
    a=argparse.ArgumentParser()
    a.add_argument('--out',type=Path,default=Path('documents'))
    a.add_argument('--draft',action='store_true')
    a.add_argument('dirs',nargs='+',type=Path,help='directory with en and es subdirectories')
    p=a.parse_args()
    base=p.out.resolve()
    base.mkdir(exist_ok=True,parents=True)
    cache=base/'.work'
    cache.mkdir(exist_ok=True)
    env['HOME']=env['TMPDIR']=str(cache)
    for k in ('TEXMFVAR','TEXMFCONFIG','TEXMFCACHE'):
        env[k]=str(cache/k)
        Path(env[k]).mkdir(exist_ok=True)
    release=run(cache,['pdflatex','--version']).splitlines()[0]
    bib=run(cache,['bibtex','--version']).splitlines()[0]
    print(release,bib,flush=True)
    for root in p.dirs:
        doc=root.name
        target=base/doc
        target.mkdir(exist_ok=True)
        results={}
        for lang in ['en','es']:
            src=(root/lang).resolve()
            main,=list(src.glob('*.tex'))
            job=main.stem
            tex=main.read_text(encoding='utf-8')
            need(tex.count(r"\author{Javier N\'u\~nez Gallego-Albertos}")==1,job+' author')
            potential=re.findall(r"(?i)\b(?:agente? [1234]|checkpoints?\s*[1-4]|cp[1-4]|nexus|aporithm|valid_with_scope|mathematical_goal_met|ckpt_root1|root0|global-first|ASTRA|P29|P11|T142|TE0[89]|C0[57]|IP\d+|B[0-8]\d|R[1-4]|R15[01]|S(?:1|2)\d\d)\b|(?-i:\b[A-Z]):[\\/](?:Users|Proyectos|Program Files|Windows|home|tmp|work|[A-Za-z0-9._-]+[\\/])",tex)
            if potential:print('potential terms',job,potential[:15])
            inp=[main.name]
            for d in ['figures','anc']:
                inp.extend(f.relative_to(src).as_posix() for f in (src/d).rglob('*') if f.is_file() and (f.suffix in {'.pdf','.csv','.txt','.tsv','.json'} or (d=='anc' and (f.suffix=='.py' or f.name.endswith('.json.gz')))))
            need(all(not (src/x).is_symlink() for x in inp),job)
            temp=Path(tempfile.mkdtemp(prefix=job+'-',dir=cache))
            orig=temp/'bib'
            twin=temp/'unpack'
            orig.mkdir();twin.mkdir()
            for f in inp+['references.bib']:
                dest=orig/f
                dest.parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(src/f,dest)
            cmd=['pdflatex','-no-shell-escape','-halt-on-error','-file-line-error','-interaction=batchmode',main.name]
            run(orig,cmd);run(orig,['bibtex',job]);run(orig,cmd);run(orig,cmd)
            r=check(orig,job)
            blg=(orig/(job+'.blg')).read_text(errors='replace')
            bw=[s for s in blg.splitlines() if s.startswith('Warning--')]
            if bw: print('bibtex warnings',bw)
            arc=temp/(job+'_arxiv.tar.gz')
            content=inp+[job+'.bbl']
            pack(orig,content,arc)
            with tarfile.open(arc,'r:gz') as f:
                need(sorted(f.getnames())==sorted(content),job)
                f.extractall(twin,filter='data')
            for x in content:need(digest(orig/x)==digest(twin/x),x)
            run(twin,cmd);run(twin,cmd);run(twin,cmd)
            clone=check(twin,job)
            for ext in ('.pdf','.aux','.bbl'):
                need(digest(orig/(job+ext))==digest(twin/(job+ext)),job+ext+' not byte-identical '+str(temp))
            need(clone==r,job+' archive aux')
            for k in ['theorem','lemma','proposition','prop','corollary','cor','remark','definition','example','equation','align','gather','figure','table','proof']:
                r.setdefault('counts',{})[k]=tex.count(r'\begin{'+k+'}')
            r['sections']=len(re.findall(r'\\section(?:\[.*?\])?\{',tex))
            r['labels']=sorted(r['labels'])
            r['refs']=sorted(r['refs'])
            r.update(pdflatex=release,bibtex=bib,bibtex_warnings=bw,flags=potential,clean_archive_byte_match=True,
                     inputs={x:digest(orig/x) for x in sorted(content+['references.bib'])},
                     pdf=digest(orig/(job+'.pdf')),archive=digest(arc),bytes=arc.stat().st_size)
            need(arc.stat().st_size<15000000,job+' archive size')
            print(job,r['pages'],'pages',r['max_width_pt'],'pt',r['sections'],'sections',len(r['labels']),'labels',len(r['refs']),'refs',r['pdf'],flush=True)
            if not p.draft: need(not (potential or r['issues'] or bw) and r['max_width_pt']<=1.0,job+' typesetting')
            out=target/lang
            out.mkdir(exist_ok=True)
            for f in content+['references.bib',job+'.pdf']:
                dest=out/f
                dest.parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(orig/f,dest)
            shutil.copyfile(arc,out/arc.name)
            for ext in ('.log','.blg','.aux'):
                shutil.copyfile(orig/(job+ext),target/(job+ext))
            results[lang]=r
        for key in ['counts','sections','structure','labels','refs']:
            x,y=[results[lang][key] for lang in ('en','es')]
            if x!=y:
                print('LANGUAGE DIFFERENCE',key,str(x)[:450],str(y)[:450])
                need(p.draft,doc+' '+key)
        (target/'typesetting.json').write_text(json.dumps(results,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
if __name__=='__main__':main()
