"""Recover missing import digests by re-elaborating and byte-comparing the original object."""
import json,re,shutil,sys
from pathlib import Path
import forest_native_run as driver
from forest_native_build import digest
from rebuild_lean import SUITE,HERE,STATE,receipt,inputs,build_order
WORK=SUITE/"build/lean-legacy-replay"
SHARED=SUITE/"build/joint-native"
DIRECT=SUITE/"build/forest-direct-cor-native"

def certificate(name,key):
    note=WORK/(name+".independent.json")
    if not note.is_file():return False
    d=json.loads(note.read_bytes())
    original=receipt(name)
    log=WORK/(name+".log.json")
    if (d["source"]!=key[0] or d["imports"]!=key[1] or not log.is_file()
        or d["log"]!=digest(log) or d["original_receipt"]!=digest(HERE/"receipts"/(name+".json"))):
        return False
    r=json.loads(log.read_bytes())
    return (r["returncode"]==0 and 0<r["seconds"]<60 and r["threads"]==1 and
            r["output"]==original["output"] and r["source_sha256"]==digest(WORK/(name+".lean"))==d["source"] and
            r["object_sha256"]==digest(WORK/(name+".olean"))==d["object"]==original["olean"])

def copy_same(src,dest):
    if not dest.is_file() or digest(dest)!=digest(src):shutil.copyfile(src,dest)
    assert digest(src)==digest(dest)

def reproduce(name):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",name):raise ValueError(name)
    WORK.mkdir(exist_ok=True)
    spec=SHARED/"lean_native.sh"
    shell=spec.read_bytes().replace(b"exec /usr/bin/setpriv",b"ulimit -s 65536\nexec /usr/bin/setpriv")
    (WORK/"lean_native.sh").write_bytes(shell)
    source=HERE/(name+".lean")
    key=inputs(name)
    if certificate(name,key):return
    orig=receipt(name)
    assert orig["source"]==key[0] and digest(source.with_suffix(".olean"))==orig["olean"]
    copy_same(source,WORK/source.name)
    restrictions=["-s","65536"] if name.startswith(("Main_ForestArchiveUpper","Main_ForestMask")) else []
    flags=[]
    libraries={}
    code=source.read_text(encoding="utf-8")
    if re.search(r"^theorem .*?\b(finalTable|clipTable)\b[^\n]*by native_decide",code,re.M):
        direct=json.loads((DIRECT/"direct-manifest.json").read_bytes())
        shared=json.loads((SHARED/"build-manifest.json").read_bytes())
        for base,f,meta in ((SHARED,"libArchiveRat.so",shared),(DIRECT,"libDirectForestIR.so",direct)):
            assert digest(base/f)==meta["files"][f]
            copy_same(base/f,WORK/f)
            libraries[f]=digest(base/f)
        flags=["--load-dynlib=./libArchiveRat.so","--load-dynlib=./libDirectForestIR.so",
               "--plugin=./libDirectForestIR.so","-Dinterpreter.prefer_native=true"]
    driver.OUT=WORK
    r=driver.run(name,[*restrictions,*flags,"-o",name+".olean",source.name],59,independent=True)
    assert r["returncode"]==0 and r["seconds"]<60,name
    assert inputs(name)==key and r["object_sha256"]==orig["olean"] and r["output"]==orig["output"],name
    note=dict(source=key[0],imports=key[1],object=orig["olean"],native_libraries=libraries,
              log=digest(WORK/(name+".log.json")),original_receipt=digest(HERE/"receipts"/(name+".json")))
    p=WORK/(name+".independent.json")
    tmp=p.with_suffix(".pending");tmp.write_bytes((json.dumps(note,indent=2)+"\n").encode());tmp.replace(p)
    assert certificate(name,key)
    print("identical",name,round(r["seconds"],3),flush=True)

if __name__=="__main__":
    state=json.loads(STATE.read_bytes())
    modules=sys.argv[1:] or [n for n in build_order() if receipt(n) and not "local_import_sha256" in receipt(n) and state["verified"].get(n)!=inputs(n)]
    for mod in modules:reproduce(mod)
