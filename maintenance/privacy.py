"""Read-only screening. Never unpickle, extract into the work tree or echo matches."""
import argparse, bz2, collections, gzip, hashlib, io, json, logging, pathlib, re
import subprocess, sys, tarfile, zipfile
from pypdf import PdfReader

logging.disable(logging.CRITICAL)
P = pathlib.Path
BASE = 'd26e5a482204e59e8509d5843cd43778425c6415'
LIMIT = 256 << 20
counts = collections.Counter()
issues = []
secret = re.compile(
    rb'-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----|(?:gh[pousr]_|github_pat_)[a-zA-Z0-9_]{30,}'
    rb'|(?:AKIA|ASIA)[A-Z0-9]{16}|sk-(?:proj-)?[a-zA-Z0-9_-]{30,}|xox[baprs]-[a-zA-Z0-9-]{15,}'
    rb'|AIza[0-9A-Za-z_-]{35}|https?://[^/\s:@]+:[^/\s@]{6,}@'
    rb'|(?i:(?:api[_-]?key|password|access[_-]?token|client[_-]?secret)["\x27 ]{0,3}[:=]\s*["\x27]?[a-z0-9._+/=-]{14,})')
paths = re.compile(rb'[A-Za-z]:[\\/]+(?:Users|Proyectos|Windows|Documents and Settings)[\\/]+|/(?:Users|home)/[a-zA-Z0-9._-]+/|/root/\.(?:ssh|config|codex)/')
private = re.compile(r'(?i)(?:^|/)(?:\.env(?:\..*)?|\.codex|\.aporithm|\.ssh|\.aws|id_rsa|id_ed25519|\.netrc|sessions?|chat_history|credentials\.json)(?:$|/)|\.(?:p12|pfx|pem|key)$')

def git(*args):
    return subprocess.check_output(['git', *args])

def signal(name, code, frozen=False):
    if frozen and code in ('location','sensitive-name'):
        counts['baseline-'+code] += 1
    else:
        issues.append((name if not secret.search(name.encode()) else 'redacted',code))

def content(name, b, frozen):
    if secret.search(b):
        signal(name,'credential-pattern')
    if paths.search(b):
        signal(name,'location',frozen)

def scan(name, b, frozen=False, depth=0):
    if private.search(name):
        signal(name,'sensitive-name',frozen)
    if len(b)>LIMIT or depth>6:
        raise ValueError('limit')
    counts['members' if depth else 'roots'] += 1
    content(name, name.encode(), frozen)
    if b'\x00' in b[:256] and b[:2] in (b'\xff\xfe',b'\xfe\xff'):
        content(name, b.decode('utf-16','replace').encode(), frozen)
    content(name,b,frozen)
    if b.startswith(b'%PDF-'):
        counts['pdf'] += 1
        doc = PdfReader(io.BytesIO(b))
        content(name,repr(dict(doc.metadata or {})).encode(),frozen)
        if '/Metadata' in doc.root_object:
            content(name,doc.root_object['/Metadata'].get_data(),frozen)
        for page in doc.pages:
            content(name,page.extract_text().encode(),frozen)
        if doc.attachments:
            signal(name,'embedded-file')
    elif b.startswith(b'PK\x03\x04'):
        counts['zip'] += 1
        with zipfile.ZipFile(io.BytesIO(b)) as z:
            for e in z.infolist():
                if e.file_size>LIMIT: raise ValueError('zip limit')
                if not e.is_dir():
                    scan(name+'!/'+e.filename,z.read(e),frozen,depth+1)
    elif b.startswith((b'\x1f\x8b',b'BZh')):
        counts['compressed'] += 1
        with (gzip.open if b[:2]!=b'BZ' else bz2.BZ2File)(io.BytesIO(b),'rb') as f:
            scan(name+'!',f.read(LIMIT+1),frozen,depth+1)
    elif b[257:262]==b'ustar':
        counts['tar'] += 1
        with tarfile.open(fileobj=io.BytesIO(b),mode='r:') as t:
            for e in t:
                if e.size>LIMIT or not (e.isfile() or e.isdir()): raise ValueError('tar type')
                if e.isfile(): scan(name+'!/'+e.name,t.extractfile(e).read(),frozen,depth+1)
    elif b.startswith(b'hsqs'):
        counts['squashfs-raw'] += 1
        if not frozen: signal(name,'review-new-image')

def inspect(name,b,frozen):
    try:
        scan(name,b,frozen)
    except Exception as e:
        signal(name,'unreadable-'+type(e).__name__)

def history():
    proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    for line in git('rev-list','--objects','--all').splitlines():
        key,_,name=line.partition(b' ')
        proc.stdin.write(key+b'\n')
        proc.stdin.flush()
        _,kind,size=proc.stdout.readline().split()
        b=proc.stdout.read(int(size))
        if proc.stdout.read(1)!=b'\n': raise ValueError('git batch')
        if kind in (b'blob',b'commit',b'tag'):
            inspect(name.decode(errors='replace') or kind.decode(),b,False)
    proc.stdin.close()
    if proc.wait(): raise ValueError('git failed')

def worktree():
    base={}
    for line in git('ls-tree','-rz',BASE).split(b'\0'):
        if line:
            desc,name=line.split(b'\t',1)
            base[name.decode()]=desc.split()[-1].decode()
    for raw in git('ls-files','-z','--cached','--others','--exclude-standard').split(b'\0'):
        if not raw: continue
        name=raw.decode()
        p=P(name)
        if p.is_symlink() or not p.is_file() or p.stat().st_size>LIMIT:
            signal(name,'missing-link-or-large')
            continue
        b=p.read_bytes()
        oid=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        inspect(name,b,base.get(name)==oid)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--history',action='store_true',help='show even frozen findings in all local revisions')
    args=ap.parse_args()
    (history if args.history else worktree)()
    print(json.dumps(dict(counts=counts,review=issues),indent=2))
    sys.exit(bool(issues))
