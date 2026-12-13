"""Build a deterministic reading and reproduction archive from a clean local commit."""
from pathlib import Path
import gzip, hashlib, io, json, subprocess, sys, tarfile
BASE='d26e5a482204e59e8509d5843cd43778425c6415'
def git(*args):
    return subprocess.check_output(['git',*args])
def tree(ref):
    return {name.decode():desc.split()[2].decode() for row in git('ls-tree','-rz',ref).split(b'\0') if row
            for desc,name in [row.split(b'\t',1)]}
def dump(x):
    return (json.dumps(x,ensure_ascii=False,indent=2,sort_keys=True)+'\n').encode()
def package(out):
    if out.resolve().is_relative_to(Path.cwd()):raise ValueError('destination outside checkout required')
    if git('status','--porcelain'):raise ValueError('use a clean checkout')
    rev=git('rev-parse','HEAD').decode().strip()
    prev,now=tree(BASE),tree(rev)
    delta={n:{'base_blob':prev.get(n),'candidate_blob':now.get(n)} for n in prev.keys()|now.keys() if prev.get(n)!=now.get(n)}
    selected=set(json.loads(Path('v2/MANIFEST.json').read_bytes())['sources'])|{'v2/MANIFEST.json'}
    selected.update(n for n in delta if n in now and (n.startswith(('maintenance/','.github/')) or n.endswith('.md')))
    import re, html, posixpath
    from urllib.parse import urlsplit,unquote
    targets=selected|{p.as_posix() for n in selected for p in Path(n).parents}
    for n in selected:
        if not n.lower().endswith('.md'):continue
        for match in re.finditer(r'\[[^\]\n]*?\]\(([^()\n]*(?:\([^()\n]*\)[^()\n]*)*)\)',Path(n).read_text('utf-8-sig')):
            url=urlsplit(html.unescape(match[1]).strip())
            if url.scheme or url.netloc or not url.path:continue
            dest=posixpath.normpath(posixpath.join(posixpath.dirname(n),unquote(url.path)))
            if dest not in targets:raise ValueError((n,dest))
    out.mkdir(exist_ok=False)
    bundle=out/'review-sources.tar.gz'
    info={'base':BASE,'commit':rev,'changes':delta,'sha256':{}}
    with bundle.open('xb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=5) as z,tarfile.open(fileobj=z,mode='w|',format=tarfile.GNU_FORMAT) as tar:
        for n in sorted(selected):
            b=Path(n).read_bytes()
            if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!=now[n]:raise ValueError(n)
            info['sha256'][n]=hashlib.sha256(b).hexdigest()
            member=tarfile.TarInfo(n)
            member.size=len(b)
            member.mode=0o755 if n.endswith('.sh') else 0o644
            tar.addfile(member,io.BytesIO(b))
    with tarfile.open(bundle) as tar:
        actual={x.name:hashlib.file_digest(tar.extractfile(x),'sha256').hexdigest() for x in tar}
        if actual!=info['sha256']:raise ValueError('archive mismatch')
    note=out/'changes.json'
    note.write_bytes(dump(info))
    (out/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.name+'\n' for p in (bundle,note)),encoding='ascii',newline='\n')
    print(rev,len(delta),'changes',len(selected),'members')
if __name__=='__main__':package(Path(sys.argv[1]))
