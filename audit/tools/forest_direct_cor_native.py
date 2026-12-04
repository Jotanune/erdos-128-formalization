"""One-thread official-IR checking of a named suite module in an isolated work directory."""
import json,re,sys,shutil,os
from pathlib import Path
from hashlib import sha256
from forest_direct_cor_delivery import BASE,HUB,digest
import forest_native_run as official
from forest_native_build import NATIVE,OUT as SHARED
OWN=BASE/'build/forest-direct-cor-native'
def publish(path,payload):
    tmp=path.with_name(path.name+'.'+str(os.getpid())+'.pending')
    tmp.write_bytes(payload);tmp.replace(path)

def prepare():
    OWN.mkdir(exist_ok=True)
    spec=SHARED/'lean_native.sh'
    shell=spec.read_bytes().replace(b'LD_LIBRARY_PATH="$here:',b'LD_LIBRARY_PATH="$here/../joint-native:$here:')
    dest=OWN/'lean_native.sh'
    if not dest.exists() or dest.read_bytes()!=shell:publish(dest,shell)
    return spec

def run(name,src,extra=None,*,independent=False):
    if independent and not name.startswith("Main_ForestDenseHull"):
        raise ValueError("The second worker requires a disjoint immutable hull cohort")
    spec=prepare()
    source=HUB/(name+'.lean');rpath=HUB/'receipts'/(name+'.json');olean=HUB/(name+'.olean')
    if not source.exists() or source.read_bytes()!=src.encode():publish(source,src.encode())
    if rpath.exists() and olean.exists():
        r=json.loads(rpath.read_bytes())
        if digest(source)==r['source'] and digest(olean)==r['olean']:return True
    key=digest(source)
    locals_={n:digest(HUB/(n+'.olean')) for n in re.findall(r'^import ([\w.]+)$',src,re.M) if (HUB/(n+'.lean')).is_file()}
    copy=OWN/source.name
    publish(copy,source.read_bytes())
    # The binary libraries are read at their authoritative paths. The executable,
    # temporary files, compiler output and all logs remain under this task.
    args=[a.replace('=./lib','=../joint-native/lib') for a in NATIVE]
    if extra:args.extend(extra)
    official.OUT=OWN
    result=official.run(name,args+['-o',name+'.olean',name+'.lean'],56,independent=independent or name.startswith('Main_ForestDirectCorVector'))
    notes=result['output']
    if result['returncode'] or re.search(r'\b(?:sorryAx|warning:|error:)',notes):return False
    assert '#print axioms' in src and "depends on axioms" in notes and 'Lean.ofReduceBool' in notes
    assert key==digest(source)==digest(copy) and all(v==digest(HUB/(n+'.olean')) for n,v in locals_.items())
    tmp=olean.with_suffix('.olean.pending');shutil.copyfile(OWN/olean.name,tmp);tmp.replace(olean)
    version=json.loads((HUB/'receipts'/'Main_ForestDirectCorLinkedRows.json').read_bytes())['version']
    record=dict(module=name,version=version,threads=1,timeout_seconds=60,seconds=result['seconds'],source=digest(source),
        olean=digest(olean),output=notes,native_build_manifest=digest(SHARED/'build-manifest.json'),
        local_import_sha256=locals_,native_runner=digest(OWN/'lean_native.sh'),original_runner=digest(spec),native_log=digest(OWN/(name+'.log.json')))
    if extra:
        manifest=OWN/'direct-manifest.json'
        if any('FrozenArchiveIR' in e for e in extra):manifest=SHARED/'frozen-native.json'
        if name.startswith('Main_ForestDirectCorVector'):manifest=SHARED/'vector-native.json'
        record['additional_library_manifest']=digest(manifest)
    publish(rpath,(json.dumps(record,ensure_ascii=False,indent=2)+'\n').encode())
    return True
