"""Replay all 31 readers and three controls in a new directory. No optimisation."""
import zipfile, time, sys, shutil, os, stat, hashlib, subprocess, json, argparse
from pathlib import Path, PurePosixPath
V=Path(__file__).resolve().parents[1]
PIN='da1a87343366cb4d408a7a4573dd40cf4346132ce63f4768db75cff23d51a259'
def need(b,n):
    if not b: raise RuntimeError(n)
def digest(f):
    with open(f,'rb')as a:return hashlib.file_digest(a,'sha256').hexdigest()
def unpack(src,out):
    need(digest(src)==PIN,'certificate digest')
    out.mkdir(parents=True,exist_ok=False)
    files={}
    with zipfile.ZipFile(src) as z:
        for i in z.infolist():
            name=i.filename
            p=PurePosixPath(name)
            need(str(p)==name and not p.is_absolute() and '..' not in p.parts and name not in files
                 and not any(c in name for c in ':\\\0') and not stat.S_ISLNK(i.external_attr>>16),name)
            dest=out/p
            need(dest.resolve().is_relative_to(out),name)
            dest.parent.mkdir(parents=True,exist_ok=True)
            with z.open(i) as a,dest.open('xb') as b:
                shutil.copyfileobj(a,b)
            files[name]=digest(dest)
    need(len(files)==423,'archive size')
    return files
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--out',required=True,type=Path,help='A new directory outside the sources')
    a.add_argument('--exact',type=Path,default=V/'review/public',help='Directory containing the inner certificate zip')
    opt=a.parse_args()
    base=opt.out.resolve()
    need(not base.is_relative_to(V) and not V.is_relative_to(base),'choose a separate directory')
    need(sys.implementation.name=='cpython' and sys.version_info[:2]==(3,12),'use CPython 3.12')
    need(__debug__,'enable Python assertions')
    files=unpack(opt.exact/'erdos128-23-1000-certificates.zip',base/'inputs')
    readers=json.loads((opt.exact/'reproduction.json').read_bytes())['observations']
    start=time.monotonic()
    env=dict(os.environ,OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',
             PYTHONDONTWRITEBYTECODE='1')
    with (base/'replay.txt').open('wb') as log:
        proc=subprocess.run([sys.executable,'-I','-S','-B','verify.py'],cwd=base/'inputs',
                            env=env,stdout=log,stderr=subprocess.STDOUT,timeout=2560)
    lines=(base/'replay.txt').read_text(encoding='utf-8').splitlines()
    print(*lines,sep='\n')
    need(proc.returncode==0,'check the replay log')
    def key(seq):
        return [s.rsplit(' ',1)[0] if s[:2].isdigit() else s for s in seq if s[:2].isdigit() or s.startswith('CHECK ')]
    done=key(lines)
    need(len(done)==34 and done==key(readers),'reader list differs from reference')
    need('PASS exact certificate replay for beta < 23/1000, 31 readers and 3 additional checks' in lines,
         'missing positive result')
    found={p.relative_to(base/'inputs').as_posix():digest(p) for p in (base/'inputs').rglob('*') if p.is_file()}
    need(found==files,'inputs changed')
    record=dict(archive=PIN,inputs=files,readers=done,python=sys.version,seconds=round(time.monotonic()-start,3),
                exit=0,replay_sha256=digest(base/'replay.txt'))
    (base/'record.json').write_bytes((json.dumps(record,indent=2,sort_keys=True)+'\n').encode())
    print('All checks completed. Input hashes agree.')
