"""Authenticate a previous stage before any of its modules are imported."""
import hashlib, json, os, shutil, sys
from pathlib import Path

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def validate(out, reference):
    objects=out/'obj'
    receipts=out/'receipts'
    if any(p.is_symlink() for p in out.rglob('*')):
        raise ValueError('checkpoint contains a link')
    names={f.stem for f in receipts.glob('*.json')}
    allowed={'checkpoint.json'}
    if not names or not names<=reference.keys():
        raise ValueError('empty or foreign module set')
    for n in names:
        ref=reference[n]
        r=receipts/(n+'.json')
        info=json.loads(r.read_bytes())
        obj=objects/(n.replace('.','/')+'.olean')
        allowed.update((r.relative_to(out).as_posix(),obj.relative_to(out).as_posix()))
        if (info['module']!=n or not info['ok'] or info['exit']!=0 or info['threads']!=1
            or not 0<info['seconds']<=60 or sha(obj)!=ref['object']
            or any(info[k]!=ref[k] for k in ('key','source','object','dependencies','inputs'))
            or not (reference.keys() & ref['dependencies'].keys())<=names):
            raise ValueError(n)
    if {p.relative_to(out).as_posix() for p in out.rglob('*') if p.is_file()}-allowed:
        raise ValueError('unexpected checkpoint files')
    return len(names)

def resources(temp):
    disk=shutil.disk_usage(temp).free
    mem=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemTotal:')))*1024
    cap=Path('/sys/fs/cgroup/memory.max')
    if cap.is_file() and cap.read_text().strip().isdigit():mem=min(mem,int(cap.read_text()))
    print('Free bytes',disk,'memory limit',mem)
    if disk<12_000_000_000 or mem<12_000_000_000:
        raise RuntimeError('Insufficient runner resources. Inspect image and disk usage.')

if __name__=='__main__':
    temp=Path(os.environ['RUNNER_TEMP'])
    op=sys.argv[1]
    if op=='resources':
        resources(temp)
    else:
        out=temp/'objects'
        n=validate(out,json.loads(Path('v2/reference/closure.json').read_bytes()))
        meta={'commit':os.environ['GITHUB_SHA'],'run':os.environ['GITHUB_RUN_ID'],'stage':int(sys.argv[2]),'modules':n}
        p=out/'checkpoint.json'
        if op=='save':p.write_text(json.dumps(meta))
        elif op!='resume' or json.loads(p.read_bytes())!=meta:raise ValueError('stage provenance')
        print(op,meta)
