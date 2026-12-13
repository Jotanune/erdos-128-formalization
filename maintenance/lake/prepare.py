"""Index verified object trees for Lake, without writing through directory links."""
import os, json, hashlib
from pathlib import Path
src=Path(os.environ['OBJECTS']).resolve(strict=True)
lock=json.loads(Path('../../v2/reference/closure.json').read_bytes())
refs={k.replace('.','/')+'.olean':v['object'] for k,v in lock.items()}
if set(refs)!={f.relative_to(src).as_posix() for f in src.rglob('*.olean')}:
    raise ValueError('Use the separate obj directory of the main proof build')
for n,h in refs.items():
    with (src/n).open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=h:raise ValueError(n)
out=Path('.lake/build/lib/lean')
seen=set()
for base in [src,*[Path(p).resolve(strict=True) for p in os.environ['MATHLIB_PATH'].split(':') if p]]:
    for f in base.rglob('*.olean*'):
        if not f.name.endswith(('.olean','.olean.private','.olean.server')):continue
        dest=out/f.relative_to(base)
        if dest in seen:
            if dest.read_bytes()!=f.read_bytes():raise ValueError("conflicting upstream objects "+str(dest))
            continue
        seen.add(dest)
        dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.is_symlink() and dest.resolve()==f.resolve():continue
        if dest.exists() or dest.is_symlink():raise ValueError(dest)
        dest.symlink_to(f)
print(len(refs),'authenticated project objects. Upstream paths supplied by user.')
