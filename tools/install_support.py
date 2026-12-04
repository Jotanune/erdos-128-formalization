"""Authenticate and safely install the single released reproduction-support asset."""
import argparse, hashlib, json, os, pathlib, shutil, tarfile
ROOT=pathlib.Path(__file__).resolve().parents[1]
def sha(path):
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def require(ok,message):
 if not ok:raise ValueError(message)
def install(archive):
 m=json.loads((ROOT/'PUBLICATION_MANIFEST.json').read_bytes())
 asset=m['support_asset'];require(archive.stat().st_size==asset['bytes'] and sha(archive)==asset['sha256'],'Support archive digest or size mismatch')
 scientific=json.loads((ROOT/'SCIENTIFIC_MANIFEST.json').read_bytes())
 expected={r:v for r,v in m['files'].items() if v['distribution']=='support' or r.startswith('runtime/licenses/')}
 seen=set()
 with tarfile.open(archive,'r:gz') as tar:
  for member in tar:
   rel=member.name;require(rel in expected and rel not in seen and member.isfile(),'Unexpected support member: '+rel)
   path=pathlib.PurePosixPath(rel)
   require(not path.is_absolute() and not set(path.parts)&{'..','.'} and '\\' not in rel and ':' not in rel,'Unsafe support path')
   dest=ROOT.joinpath(*path.parts)
   require(dest.resolve().is_relative_to(ROOT) and not dest.is_symlink(),'Support path escapes repository')
   info=expected[rel];require(member.size==info['bytes'],'Support member length changed')
   dest.parent.mkdir(parents=True,exist_ok=True)
   temporary=dest.with_name(dest.name+'.pending-publication-install')
   with tar.extractfile(member) as src,temporary.open('wb') as out:shutil.copyfileobj(src,out)
   require(sha(temporary)==info['sha256'],'Support member digest changed: '+rel)
   if dest.exists():
    require(dest.stat().st_size==info['bytes'] and sha(dest)==info['sha256'],'Refusing to overwrite changed file: '+rel)
    temporary.unlink()
   else:temporary.replace(dest)
   os.chmod(dest,scientific['files'][rel]['mode']);seen.add(rel)
 require(seen==set(expected),'Incomplete support archive')
 print('Installed and authenticated',len(seen),'support members.')
if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=pathlib.Path)
 install(p.parse_args().archive.resolve(strict=True))
