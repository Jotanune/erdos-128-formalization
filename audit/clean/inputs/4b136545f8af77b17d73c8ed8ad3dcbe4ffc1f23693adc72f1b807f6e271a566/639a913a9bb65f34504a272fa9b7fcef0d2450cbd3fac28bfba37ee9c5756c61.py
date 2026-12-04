"""Audit an extracted scientific release and reconstruct its proofs or bilingual papers."""
import argparse
import csv
from contextlib import contextmanager
from functools import lru_cache
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import time
from fractions import Fraction
from pathlib import Path, PurePosixPath

BASE=Path(__file__).resolve().parents[1]
THREADS={k:"1" for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","RAYON_NUM_THREADS")}
MATHLIB="308445d7985027f538e281e18df29ca16ede2ba3"

def check(ok,message):
    if not ok:raise ValueError(message)

def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

@lru_cache(maxsize=16384)
def plain_directory(base,directory):
    if directory==base:return
    check(directory.is_relative_to(base),"Directory escapes the release: "+str(directory))
    plain_directory(base,directory.parent)
    check(not directory.is_symlink(),"A released directory is a symbolic link: "+str(directory))


def under(base,rel):
    a=PurePosixPath(rel)
    check(rel==a.as_posix() and a.parts and not a.is_absolute() and not (set(a.parts)&{"",".",".."}) and
          not any(c in rel for c in ("\\",":","\0")),"Invalid relative path: "+rel)
    p=base.joinpath(*a.parts)
    # All parts are literal safe relative names. Inspect each intermediate directory
    # once in a pass over an immutable release (especially important on WSL/DrvFS).
    plain_directory(base,p.parent)
    check(not p.is_symlink(),"Path leaves the release: "+rel)
    return p

def integrity(m, action="check"):
    check(m["schema"]==1 and m["mathlib"]==MATHLIB and m["lean"]=="4.21.0","Unexpected environment")
    selected=set(m["files"])
    if action=="papers":
        selected={k for k in m["files"] if k.startswith("runtime/tex/")}
        selected.update(m["english_archives"])
        for edition in m["editions"].values():
            selected.update(edition["inputs"]);selected.add(edition["pdf"])
            bib=edition["directory"]+"/references.bib"
            if bib in m["files"]:selected.add(bib)
    elif action=="regional":
        regional=m["regional_replays"]
        selected={regional["reader"],regional["index"],*regional["receipts"].values(),*regional["inputs"].values()}
    elif action=="lean":
        selected={k for k in m["files"] if k.startswith(("proofs/","native/","runtime/cache/","runtime/toolchain/"))}
    for rel in sorted(selected):
        item=m["files"][rel]
        p=under(BASE,rel)
        check(p.is_file() and p.stat().st_size==item["bytes"] and sha(p)==item["sha256"],rel)
    if action=="regional":
        print(len(selected),"files verified for the five regional replays",flush=True)
        return
    check(len(m["editions"])==8 and len(m["english_archives"])==4,"Edition counts")
    if action=="papers":
        print(m["status"],len(selected),"typesetting inputs and targets verified",flush=True)
        return
    for mod,rec in m["modules"].items():
        check(re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*",mod) and all(k in m["modules"] for k in rec["dependencies"]),mod)
        original=json.loads(under(BASE,rec["receipt"]).read_bytes())
        check(original["module"]==mod and original["source"]==m["files"][rec["source"]]["sha256"] and
              original["olean"]==m["files"][rec["object"]]["sha256"],mod)
    if action=="check" and m["status"]=="Verified scientific release":
        check_control_annex()
        rebuilt=m["clean_reconstruction"]
        check(rebuilt["complete"] is True and rebuilt["modules"]==len(m["modules"]) and set(rebuilt["proofs"])==set(m["modules"]),"Clean proof population")
        scopes=proof_scopes(m,sequence(m["modules"],[]))
        check(scopes==rebuilt["scopes"] and set(rebuilt["editions"])==set(m["editions"]),"Rebuilt closures and documents")
        for mod,path in rebuilt["proofs"].items():
            note=json.loads(under(BASE,path).read_bytes());cfg=m["modules"][mod]
            original=json.loads(under(BASE,cfg["receipt"]).read_bytes())
            check(note["closure_sha256"]==scopes[mod] and note["olean"]==m["files"][cfg["object"]]["sha256"]
                  and note["threads"]==1 and 0<note["seconds"]<=min(60,original.get("timeout_seconds",60))
                  and note["output"].strip()==original["output"].strip(),mod)
        history=rebuilt["provenance"];archived={}
        for key,session in history["snapshots"].items():
            path=session["manifest"]
            check(m["files"][path]["sha256"]==key,"Rebuild input manifest: "+key)
            before=json.loads(under(BASE,path).read_bytes())
            archived[key]=proof_scopes(before,sequence(before["modules"],[]))
            for h,workers in session["drivers"].items():
                check(all(m["files"][w["driver"]]["sha256"]==h for w in workers),"Rebuild driver: "+h)
        expected=set()
        for mod,path in rebuilt["proofs"].items():
            note=json.loads(under(BASE,path).read_bytes())
            if "release" not in note:continue
            expected.add(mod);key=note["release"];driver=history["driver_by_module"][mod]
            check(archived[key][mod]==scopes[mod] and driver in history["snapshots"][key]["drivers"]
                  and note.get("driver_sha256",driver)==driver,mod+" original compiler")
        check(expected==set(history["driver_by_module"]) and len(expected)==rebuilt["newly_elaborated_in_staging"] and
              len(rebuilt["proofs"])-len(expected)==rebuilt["earlier_independent_elaborations"],"Isolated rebuild population")
        signatures={}
        for job,note in rebuilt["editions"].items():
            rec=m["editions"][job]
            check(note["pdf"]==m["files"][rec["pdf"]]["sha256"] and note["maximum_overfull_pt"]<=5,job)
            check(_paper_log(under(BASE,note["log"]))==note["maximum_overfull_pt"],job+" log")
            current=_paper_structure(under(BASE,note["aux"]))
            check(current==_paper_structure(under(BASE,"audit/typesetting/original/"+job+"/"+job+".aux")),job+" numbering")
            signatures[job]=current
            bib=rec["directory"]+"/references.bib"
            input_names=set(rec["inputs"])|({bib} if bib in m["files"] else set())
            check(note["sources"]=={k:m["files"][k]["sha256"] for k in input_names},job+" sources")
            check(note["bibliography"]==note["sources"][rec["directory"]+"/"+job+".bbl"],job+" bibliography")
            if job.endswith("_en"):
                arc=note["clean_archive"];path=arc["archive"]
                check(path in m["english_archives"] and PurePosixPath(path).parent.as_posix()==rec["directory"]
                      and arc["archive_sha256"]==m["files"][path]["sha256"] and arc["members"]==len(rec["inputs"])
                      and arc["pdf_sha256"]==note["pdf"] and arc["maximum_overfull_pt"]<=5,job+" submission")
                check(_paper_log(under(BASE,arc["log"]))==arc["maximum_overfull_pt"]
                      and _paper_structure(under(BASE,arc["aux"]))==current,job+" submission structure")
        for name,value in signatures.items():
            if name.endswith("_en"):check(value==signatures[name[:-3]+"_es"],name+" bilingual structure")
        gate=m["strict_verification"]
        check(gate["returncode"]==0 and gate["command"]==["python","verify_suite.py","--check-report","--require-complete"],"Strict release gate")
        check(m["files"]["audit/strict-verification.log"]["sha256"]==gate["log"],"Release log")
        check(m["files"]["audit/lean_suite_manifest.json"]["sha256"]==gate["formal_manifest"],"Formal manifest")
        catalogue=m["documentary_sources"]
        ledger=json.loads(under(BASE,catalogue["portable_ledger"]).read_bytes())
        decisions=json.loads(under(BASE,catalogue["decisions"]).read_bytes())
        check(set(decisions["cards"])==set(ledger["cards"]) and len(ledger["cards"])==2046,"Catalogue identity")
        rows=0
        for group,name in catalogue["source_indexes"].items():
            check(m["files"][name]["sha256"]==decisions["source_sha256"][group],name)
            entries=json.loads(under(BASE,name).read_bytes())
            if group=="monograph":entries=entries["records"]
            for entry in entries:
                raw=ledger["rows"][group+"/"+entry["id"]];card=ledger["cards"][raw]
                fields={key:entry.get(value if group=="checkpoint" else key)
                        for key,value in ledger["source_fields"].items()}
                check(fields==card["statement_fields"],"Historical statement: "+raw)
                h=card["one_verified_cited_object"]["sha256"]
                check(m["files"][catalogue["objects"][h]]["sha256"]==h,"Historical source: "+raw)
            rows+=len(entries)
        check(rows==3319 and set(catalogue["cycles"])==set(decisions["cycles"])=={f"B{i:02}" for i in range(1,84)},"Catalogue populations")
        for key,source in catalogue["cycles"].items():
            hashes={m["files"][p]["sha256"] for p in source.values()}
            decision=decisions["cycles"][key];check(decision["primary_sha256"] in hashes,key)
            private=decision["locator"].get("private")
            if private:check(private["sha256"] in hashes,key)
    print(m["status"],len(selected),"checked members,",len(m["modules"]),"Lean modules",flush=True)


def check_control_annex():
    en=under(BASE,"main_paper/en/anc/physical-halves.json")
    es=under(BASE,"main_paper/es/anc/physical-halves.json")
    check(sha(en)==sha(es),"Bilingual finite control witnesses differ")
    entries=json.loads(en.read_bytes())["controls"]
    with under(BASE,"main_paper/en/anc/controls.csv").open(encoding="utf-8-sig",newline="") as stream:
        controls={r["name"]:r for r in csv.DictReader(stream)}
    check(len(entries)==len(controls)==len({r["graph"] for r in entries})==70,"Control population")
    exact=0
    for row in entries:
        name=row["graph"];control=controls[name]
        weights=row["integer_weights"];n=len(weights);total=sum(weights)
        mask=[int(bits,16) for bits in row["edge_row_masks_hex"]];f=list(map(Fraction,row["half"]))
        check(len(mask)==len(f)==n==int(control["n"]) and total>0 and
              all(isinstance(w,int) and w>=0 for w in weights),name)
        check(all(0<=v<=Fraction(w,total) for v,w in zip(f,weights)) and sum(f)==Fraction(1,2),name+" half")
        energy=Fraction(0)
        for i,bits in enumerate(mask):
            check(0<=bits<1<<n and not (bits>>i)&1,name+" adjacency")
            for j in range(i):
                adjacent=(bits>>j)&1
                check(adjacent==(mask[j]>>i)&1 and (not adjacent or not bits&mask[j]),name+" triangle-free")
                if adjacent:energy+=f[i]*f[j]
        lower=Fraction(row["lower"])
        check(lower==Fraction(control["low"])<=energy==Fraction(row["energy"])==Fraction(control["high"]),name+" energy")
        sealed=row["status"]=="exact";exact+=sealed
        check(sealed==bool(control["exact"]) and sealed==(energy==lower),name+" published bracket")
    check(exact==62,"Exact and interval control split")

def sequence(mods,requested):
    done=set();active=set();order=[]
    def visit(n):
        check(n in mods and n not in active,"Missing or cyclic module "+n)
        if n in done:return
        active.add(n)
        for k in dict.fromkeys(mods[n]["dependencies"]+mods[n].get("compiler_dependencies",[])):visit(k)
        active.remove(n);done.add(n);order.append(n)
    for n in requested or sorted(mods):visit(n)
    return order

def identity(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def proof_scopes(m, order):
    """The verifier-only identity is stable across editorial changes and unrelated new modules."""
    files = m["files"]
    environment = identity({"version": m["lean"], "mathlib": m["mathlib"], "pins": m["pins"],
                            "caches": [(p,files[p]["sha256"]) for p in m["cache_precedence"]],
                            "toolchain": {p:v["sha256"] for p,v in files.items() if p.startswith("runtime/toolchain/")}})
    inputs = {}
    for n in order:
        cfg = m["modules"][n]
        deps = sorted(set(cfg["dependencies"] + cfg.get("compiler_dependencies", [])))
        native = [(flag, value if flag == "option" else files[value]["sha256"]) for flag, value in cfg["native_flags"]]
        inputs[n] = identity({"format": 1, "environment": environment, "module": n,
                              "source": files[cfg["source"]]["sha256"], "expected_object": files[cfg["object"]]["sha256"],
                              "native": native, "imports": [(k, inputs[k]) for k in deps]})
    return inputs


def completed_run(journal, obj, scope, expected, output):
    if not (obj.is_file() and journal.is_file()):
        return False
    record = json.loads(journal.read_bytes())
    return (record.get("closure_sha256") == scope and record.get("olean") == expected == sha(obj)
            and record.get("threads") == 1 and 0 < record.get("seconds", 0) <= 60
            and record.get("output", "").strip() == output.strip())


@contextmanager
def host_slot(args):
    # The optional caller is the Windows fair scheduler, outside the WSL mount namespace.
    if not getattr(host_slot,"active",False) or Path(args[0]).name not in {"lean","gcc"}:
        yield
        return
    token=str(time.monotonic_ns())
    print("SLOT_REQUEST",token,flush=True)
    check(sys.stdin.readline().strip()=="GRANT "+token,"Host scheduler disconnected before grant")
    try:yield
    finally:print("SLOT_DONE",token,flush=True)


def proc(args,where,env,limit=60):
    with host_slot(args):
        start=time.monotonic()
        p=subprocess.run(list(map(str,args)),cwd=where,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         text=True,encoding="utf-8",errors="replace",timeout=limit)
    if p.returncode:raise RuntimeError(f"{where}: {args[0]} returned {p.returncode}\n{p.stdout[-8000:]}")
    return time.monotonic()-start,p.stdout

def caches(m,work,env,mount):
    images=[under(BASE,rel) for rel in m["cache_precedence"]]
    merged=work/"mathlib";merged.mkdir(exist_ok=True)
    if mount:
        chosen=[]
        for i,img in enumerate(images):
            folder=work/f"cache-{i}";folder.mkdir(exist_ok=True)
            proc(["mount","--no-mtab","-t","squashfs","-o","loop,ro",img,folder],work,env)
            chosen.append(folder)
        # Lean chooses a package root before opening its individual module.
        # All Mathlib directories must be presented as one union.
        proc(["mount","--no-mtab","-t","overlay","-o","ro,lowerdir="+":".join(map(str,chosen)),"overlay",merged],work,env)
    else:
        for i,img in enumerate(reversed(images)):
            marker=work/f"expanded-layer-{i}.sha256";h=m["files"][img.relative_to(BASE).as_posix()]["sha256"]
            if marker.exists():
                check(marker.read_text()==h,"Cache revision changed; select a fresh workspace")
                continue
            subprocess.run(["unsquashfs","-processors","1","-no-progress","-no-xattrs","-force","-d",str(merged),str(img)],
                           cwd=work,env=env,check=True)
            marker.write_text(h)
    return [merged]

def rebuild_plugin(m,libname,work,env,lean):
    """Regenerate the original compiler IR from freshly built owners, then relink its ELF."""
    folder=work/"plugins";folder.mkdir(exist_ok=True)
    spec=m["native_recipes"][libname];dest=folder/libname
    expected=m["files"][spec["reference"]]["sha256"]
    if dest.exists() and sha(dest)==expected:return dest
    base=["gcc","-O2","-DNDEBUG","-fPIC","-shared","-I"+str(BASE/"native/include")]
    syslib="-L"+str(BASE/"runtime/toolchain/lib/lean")
    if libname=="libArchiveRat.so":
        inputs=[str(under(BASE,x)) for x in spec["inputs"]]
        cmd=base+inputs+[syslib,"-Wl,-z,defs","-lleanshared","-o",str(dest)]
    else:
        rebuild_plugin(m,"libArchiveRat.so",work,env,lean)
        exe=under(BASE,spec["extractor"])
        shutil.copyfile(exe,folder/exe.name)
        proc([lean,"-j","1","--run",exe.name],folder,env)
        for key in ("c","symbols"):
            ref=under(BASE,spec[key])
            check(sha(folder/ref.name)==m["files"][spec[key]]["sha256"],"Re-emitted IR differs: "+ref.name)
        cmd=base+[Path(spec["c"]).name,"-L"+str(folder),"-lArchiveRat",syslib,
                  "-Wl,--version-script="+str(under(BASE,spec["export"])),"-Wl,-z,defs","-lleanshared","-o",str(dest)]
    proc(cmd,folder,env)
    check(sha(dest)==expected,"Relinked ELF differs for "+libname+"; reproduce the GCC version in native/joint/build-manifest.json")
    return dest

def reuse_proof(source_work,work,name,scope,expected,output):
    prior=source_work/"proofs"/(name+".json")
    original=source_work/"objects"/(name+".olean")
    if not completed_run(prior,original,scope,expected,output):return False
    target=work/"objects"/(name+".olean")
    partial=target.with_suffix("."+str(os.getpid())+".pending")
    shutil.copyfile(original,partial)
    check(sha(partial)==expected,"Previous rebuild changed during copy: "+name)
    partial.replace(target)
    target=work/"proofs"/(name+".json")
    partial=target.with_suffix("."+str(os.getpid())+".pending")
    shutil.copyfile(prior,partial);partial.replace(target)
    check(completed_run(target,work/"objects"/(name+".olean"),scope,expected,output),name)
    return True


def volatile_proof_inputs(m,work,layers,env):
    """Mirror only the pinned toolchain and independently checked suite imports on a private filesystem."""
    root=work/"volatile-inputs";root.mkdir(exist_ok=True)
    proc(["mount","--no-mtab","-t","tmpfs","-o","size=1536m,nosuid,nodev","tmpfs",root],work,env)
    previous=BASE/"runtime/toolchain";sysroot=root/"toolchain"
    for path,spec in m["files"].items():
        if not path.startswith("runtime/toolchain/"):continue
        rel=PurePosixPath(path).relative_to("runtime/toolchain");dest=sysroot.joinpath(*rel.parts)
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(under(BASE,path),dest);os.chmod(dest,spec["mode"])
        check(sha(dest)==spec["sha256"],"Volatile toolchain copy: "+path)
    objects=root/"objects";objects.mkdir()
    updated={**env,"LEAN_SYSROOT":str(sysroot),"LEAN_PATH":os.pathsep.join(map(str,[*layers,objects]))}
    updated["LD_LIBRARY_PATH"]=env["LD_LIBRARY_PATH"].replace(str(previous),str(sysroot))
    return sysroot/"bin/lean",updated,objects


def mirror_checked(original,folder,expected):
    if folder is not None:
        target=folder/original.name;shutil.copyfile(original,target)
        check(sha(target)==expected,"Volatile proof object: "+original.name)


def prove(m,work,names,mount,archived_native,previous=None,export=None,require_reuse=False,fast_files=False):
    import resource
    check(platform.system()=="Linux" and platform.machine()=="x86_64","Use Linux x86_64 (including WSL2)")
    objs=work/"objects";sources=work/"source";logs=work/"proofs"
    for p in (objs,sources,logs):p.mkdir(exist_ok=True)
    if require_reuse:
        check(previous is not None and not names and m["status"]=="Verified scientific release" and
              not any(objs.iterdir()) and not any(logs.iterdir()),"Fresh destination and full released closure required")
    env={**os.environ,**THREADS,"LC_ALL":"C.UTF-8","TMPDIR":str(work),"HOME":str(work)}
    layers=caches(m,work,env,mount)
    sysroot=BASE/"runtime/toolchain";lean=sysroot/"bin/lean"
    # Shipped suite reference objects are solely comparison targets.
    for layer in layers:
        check(not {p.stem for p in layer.glob("*.olean")} & set(m["modules"]),"A reference suite object occurs in a dependency cache")
    env.update(LEAN_PATH=os.pathsep.join(map(str,[*layers,objs])),LEAN_SYSROOT=str(sysroot))
    dirs=[work/"plugins"]
    if archived_native:dirs.extend([BASE/"native/joint",BASE/"native/direct"])
    dirs.extend([sysroot/"lib/lean",sysroot/"lib"])
    env["LD_LIBRARY_PATH"]=os.pathsep.join(map(str,dirs))
    disk_lean,disk_env=lean,env
    mirror=None;profile=[]
    if fast_files:
        check(mount and not require_reuse,"Volatile inputs need a private mounted compiler replay")
        lean,env,mirror=volatile_proof_inputs(m,work,layers,env)
    e,version=proc([lean,"--version"],sources,env)
    check("version 4.21.0," in version and "6741444a63ee" in version,version)
    rsoft,rhard=resource.getrlimit(resource.RLIMIT_STACK)
    if rsoft!=resource.RLIM_INFINITY and rsoft<64<<20:
        resource.setrlimit(resource.RLIMIT_STACK,(64<<20,rhard))
    order=sequence(m["modules"],names)
    scopes=proof_scopes(m,order)
    fingerprint=sha(BASE/"SCIENTIFIC_MANIFEST.json")
    driver_hash=sha(Path(__file__))
    reused={};existing=0;compiled=0
    for name in order:
        cfg=m["modules"][name];got=m["files"][cfg["object"]]["sha256"]
        loc=objs/(name+".olean");journal=logs/(name+".json")
        ref=json.loads(under(BASE,cfg["receipt"]).read_bytes())
        if completed_run(journal,loc,scopes[name],got,ref["output"]):
            check(not require_reuse,name+" destination was already populated")
            existing+=1
            mirror_checked(loc,mirror,got)
            continue
        if previous is not None and reuse_proof(previous,work,name,scopes[name],got,ref["output"]):
            if require_reuse:
                official=m["clean_reconstruction"]["proofs"][name]
                check(sha(journal)==m["files"][official]["sha256"]==sha(under(BASE,official)),
                      name+" independently rebuilt journal differs")
            reused[name]=dict(closure=scopes[name],object=got,journal=sha(journal))
            mirror_checked(loc,mirror,got)
            continue
        check(not require_reuse,"Missing independent clean object: "+name)
        src=sources/(name+".lean");shutil.copyfile(under(BASE,cfg["source"]),src)
        check(sha(src)==m["files"][cfg["source"]]["sha256"],name)
        temp=objs/(name+".pending.olean");flags=[]
        for flag,lib in cfg["native_flags"]:
            if flag=="option":
                check(lib=="-Dinterpreter.prefer_native=true",lib);flags.append(lib)
            else:
                check(flag in ("--plugin","--load-dynlib") and lib.startswith("native/"),lib)
                path=under(BASE,lib) if archived_native else rebuild_plugin(m,Path(lib).name,work,env,lean)
                flags.append(flag+"="+str(path))
        stack=["-s","65536"] if name.startswith(("Main_ForestArchiveUpper","Main_ForestArchiveUnion","Main_ForestMask","Main_ForestArchiveEntire")) else []
        deadline=min(60,ref.get("timeout_seconds",60))
        family=re.sub(r"\d+(?:_\d+)*$","",name)
        sample=mirror is not None and not flags and ref["seconds"]<36 and len(profile)<2 and family not in {p["family"] for p in profile}
        if sample:
            baseline=sources/(name+".disk-baseline.olean")
            disk_seconds,disk_output=proc([disk_lean,"-j","1",*stack,"-o",baseline,src.name],sources,disk_env,deadline)
            check(sha(baseline)==got and disk_output.strip()==ref["output"].strip(),"Disk comparison: "+name)
        sec,out=proc([lean,"-j","1",*stack,*flags,"-o",temp,src.name],sources,env,deadline)
        check(sha(temp)==got,"Rebuilt object hash differs for "+name)
        check(out.strip()==ref["output"].strip(),"Output or axiom listing differs for "+name)
        temp.replace(loc);rec={"release":fingerprint,"driver_sha256":driver_hash,"worker":work.name,"closure_sha256":scopes[name],"olean":got,"threads":1,"seconds":sec,"output":out}
        mirror_checked(loc,mirror,got)
        if sample:
            profile.append(dict(module=name,family=family,disk_seconds=disk_seconds,tmpfs_seconds=sec,
                                object=got,source=m["files"][cfg["source"]]["sha256"],closure=scopes[name]))
            (work/"fast-input-profile.json").write_text(json.dumps(profile,indent=2)+"\n",encoding="utf-8")
            print("Storage comparison",name,f"disk={disk_seconds:.3f}s tmpfs={sec:.3f}s",flush=True)
            if len(profile)==2 and sum(p["tmpfs_seconds"] for p in profile)>.95*sum(p["disk_seconds"] for p in profile):
                lean,env,mirror=disk_lean,disk_env,None
                print("Continuing with persistent input files after the paired measurements",flush=True)
        compiled+=1
        tmp=journal.with_suffix(".pending");tmp.write_text(json.dumps(rec,indent=2)+"\n");tmp.replace(journal)
        if export is not None:
            current=export/"proofs"/(name+".json");other=export/"objects"/(name+".olean")
            if not (export/"objects"/(name+".pending.olean")).exists() and not completed_run(current,other,scopes[name],got,ref["output"]):
                check(reuse_proof(work,export,name,scopes[name],got,ref["output"]),"Cannot publish independent job "+name)
        print(name,f"{sec:.3f}s",got,flush=True)
    print("Rebuilt or verified previous isolated rebuild:",len(order),"Lean modules",flush=True)
    if require_reuse:
        check(compiled==existing==0 and set(reused)==set(m["modules"]),"Exact full reuse")
        summary=dict(modules=len(order),existing_at_start=existing,compiled_in_extraction=compiled,
                     matched_independent_objects=len(reused),manifest_sha256=fingerprint,closures_sha256=identity(scopes),
                     object_journal_pairs_sha256=identity(reused),verified=reused)
        (work/"proof-reuse-summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n",encoding="utf-8")
        print("Copied and verified all independent object/journal pairs against the extracted release:",len(reused),flush=True)

def _paper_directory(work,name):
    directory=work/name
    attempt=0
    while directory.exists():
        attempt+=1
        directory=work/(name+"-run-"+str(attempt))
    directory.mkdir()
    return directory


def _paper_structure(path):
    source=path.read_text(encoding="utf-8",errors="strict")
    return (sorted(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{",source)),
            re.findall(r"\\toc(?:sub)*section \{(?:[^{}]|\{[^{}]*\})*\}\{([\d.A-Z]+)\}",source),
            re.findall(r"\\citation\{([^}]+)\}",source),
            sorted(re.findall(r"\\bibcite\{([^}]+)\}\{([^}]+)\}",source)))


def _paper_log(path):
    log=path.read_text(encoding="utf-8",errors="replace")
    check("Output written on" in log and not re.search(
        r"^!|undefined references|Citation .+ undefined|Reference .+ undefined|There were undefined|multiply defined|Rerun to get",
        log,re.MULTILINE|re.IGNORECASE),"Unresolved TeX diagnostics: "+str(path))
    widths=[float(n) for n in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide",log)]
    maximum=max(widths,default=0)
    check(maximum<=5,"Horizontal overflow in "+str(path))
    return maximum


def _paper_archive(m,record,job,archive,work,cmd,env):
    directory=record["directory"]
    expected={PurePosixPath(n).relative_to(directory).as_posix():m["files"][n] for n in record["inputs"]}
    dst=_paper_directory(work,"from-arxiv-"+job)
    seen=set()
    with tarfile.open(under(BASE,archive),"r:gz") as artifact:
        for member in artifact:
            name=member.name
            check(name in expected and name not in seen and member.isfile() and member.size==expected[name]["bytes"],
                  "Unexpected arXiv submission member: "+name)
            dest=under(dst,name);dest.parent.mkdir(parents=True,exist_ok=True)
            with artifact.extractfile(member) as source, dest.open("xb") as target:
                shutil.copyfileobj(source,target)
            check(sha(dest)==expected[name]["sha256"],"Submission input digest: "+name)
            seen.add(name)
    check(seen==set(expected) and not any(k.endswith(".bib") for k in seen),"English archive member set: "+job)
    for _ in range(3):proc(cmd,dst,env,180)
    pdf=dst/(job+".pdf");ref=m["files"][record["pdf"]]["sha256"]
    check(sha(pdf)==ref,"Rebuilt arXiv archive PDF differs: "+job)
    return dict(archive=archive,archive_sha256=m["files"][archive]["sha256"],members=len(seen),
                pdf=pdf.relative_to(work).as_posix(),pdf_sha256=ref,
                maximum_overfull_pt=_paper_log(dst/(job+".log")))


def previous_paper(m,work,job,record,source_scope,tex_scope,row):
    if not row or row.get("source_inputs_sha256")!=source_scope or row.get("compiler_scope_sha256")!=tex_scope:return False
    expected=m["files"][record["pdf"]]["sha256"]
    bibliography=record["directory"]+"/"+job+".bbl"
    if row.get("pdf_sha256")!=expected or row.get("bibliography_sha256")!=m["files"][bibliography]["sha256"]:return False
    if row.get("regenerated_with_bibtex")!=(record["directory"]+"/references.bib" in m["files"]):return False
    pdf=under(work,row["pdf"])
    if not pdf.exists() or sha(pdf)!=expected or sha(pdf.with_suffix(".bbl"))!=row["bibliography_sha256"]:return False
    if _paper_log(pdf.with_suffix(".log"))!=row["maximum_overfull_pt"] or not pdf.with_suffix(".aux").exists():return False
    if job.endswith("_en"):
        data=row.get("clean_archive",{});arc=data.get("archive")
        if arc not in m["english_archives"] or m["files"][arc]["sha256"]!=data.get("archive_sha256"):return False
        if PurePosixPath(arc).parent.as_posix()!=record["directory"] or data.get("members")!=len(record["inputs"]):return False
        archived=under(work,data["pdf"])
        if not archived.is_file() or sha(archived)!=expected or data.get("pdf_sha256")!=expected:return False
        if _paper_log(archived.with_suffix(".log"))!=data["maximum_overfull_pt"]:return False
        if _paper_structure(archived.with_suffix(".aux"))!=_paper_structure(pdf.with_suffix(".aux")):return False
    return True


def documents(m,work,resume=False):
    binpath=BASE/"runtime/tex/bin/x86_64-linux"
    env={**os.environ,**THREADS,"SOURCE_DATE_EPOCH":"1796256000","FORCE_SOURCE_DATE":"1","TZ":"UTC",
         "HOME":str(work),"TMPDIR":str(work),"PATH":str(binpath)+os.pathsep+os.environ.get("PATH","")}
    for label in ("TEXMFVAR","TEXMFCONFIG","TEXMFCACHE"):
        env[label]=str(work/label);Path(env[label]).mkdir(exist_ok=True)
    receipt=work/"paper-rebuild.json"
    previous=json.loads(receipt.read_bytes()) if resume and receipt.exists() else {}
    rebuilt={};fresh=[];matched=[]
    tex_scope=identity(sorted((n,v["sha256"]) for n,v in m["files"].items() if n.startswith("runtime/tex/")))
    for job,record in m["editions"].items():
        bibliography=record["directory"]+"/references.bib"
        used=[*record["inputs"]]+([bibliography] if bibliography in m["files"] else [])
        source_scope=identity(sorted((n,m["files"][n]["sha256"]) for n in used))
        if previous_paper(m,work,job,record,source_scope,tex_scope,previous.get(job)):
            rebuilt[job]=previous[job];matched.append(job)
            print(job,"matched its earlier independent typesetting run",rebuilt[job]["pdf_sha256"],flush=True)
            continue
        fresh.append(job);dst=_paper_directory(work,job)
        reference=record["directory"]+"/"+job+".bbl"
        for rel in record["inputs"]:
            if rel==reference and bibliography in m["files"]:continue
            p=under(BASE,rel);suffix=p.relative_to(under(BASE,record["directory"]))
            q=dst/suffix;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
        cmd=[binpath/"pdflatex","-halt-on-error","-file-line-error","-interaction=batchmode",job+".tex"]
        proc(cmd,dst,env,180)
        if bibliography in m["files"]:
            shutil.copyfile(under(BASE,bibliography),dst/"references.bib")
            proc([binpath/"bibtex",job],dst,env,180)
            check(sha(dst/(job+".bbl"))==m["files"][reference]["sha256"],"Rebuilt bibliography differs: "+job)
        for _ in range(2):proc(cmd,dst,env,180)
        check(sha(dst/(job+".pdf"))==m["files"][record["pdf"]]["sha256"],"Rebuilt PDF differs: "+job)
        rebuilt[job]=dict(source_inputs_sha256=source_scope,compiler_scope_sha256=tex_scope,
                          source=record["directory"]+"/"+job+".tex",pdf=(dst/(job+".pdf")).relative_to(work).as_posix(),
                          pdf_sha256=sha(dst/(job+".pdf")),bibliography_sha256=sha(dst/(job+".bbl")),
                          regenerated_with_bibtex=bibliography in m["files"],
                          maximum_overfull_pt=_paper_log(dst/(job+".log")))
        if job.endswith("_en"):
            archives=[a for a in m["english_archives"] if PurePosixPath(a).parent.as_posix()==record["directory"]]
            check(len(archives)==1,"Submission for "+job)
            rebuilt[job]["clean_archive"]=_paper_archive(m,record,job,archives[0],work,cmd,env)
        print(job,rebuilt[job]["pdf_sha256"],flush=True)
    tmp=receipt.with_suffix(".pending")
    tmp.write_text(json.dumps(rebuilt,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");tmp.replace(receipt)
    (work/"paper-invocation.json").write_text(json.dumps(dict(fresh=fresh,matched_previous=matched,
                manifest_sha256=sha(BASE/"SCIENTIFIC_MANIFEST.json"),receipt_sha256=sha(receipt)),indent=2)+"\n",encoding="utf-8")


def regional_audits(m):
    """Compare every mathematical field and every input digest from the original audit."""
    spec=m["regional_replays"]
    reader=under(BASE,spec["reader"])
    suite=reader.parent.parent
    env={**os.environ,**THREADS,"PYTHONUTF8":"1","PYTHONDONTWRITEBYTECODE":"1","PYTHONOPTIMIZE":"0"}
    for number in (3,5,7,8,9):
        key=f"b{number:02}";native=json.loads(under(BASE,spec["receipts"][key]).read_bytes())
        _,output=proc([sys.executable,"-I","-B",reader,"--child",str(number)],suite,env,2700)
        reproduced=json.loads(output)
        check(native["seconds"]>0 and reproduced["seconds"]>0,key)
        for record in (native,reproduced):del record["seconds"]
        check(native==reproduced,"Regional replay differs: "+key)
        print(key,native["threshold"],native["evidence_sha256"],len(native["inputs_sha256"]),"identical inputs",flush=True)


def cli():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("action",choices=("check","lean","papers","regional"))
    p.add_argument("modules",nargs="*");p.add_argument("--work",default="replay-work")
    p.add_argument("--archived-native",action="store_true",help="Use the hash-pinned ELF instead of re-emitting its checked IR and recompiling it with GCC")
    p.add_argument("--mount",action="store_true",help="Mount caches in an isolated Linux mount namespace")
    p.add_argument("--fast-files",action="store_true",help="Use verified private RAM copies of the compiler and freshly checked imports; preserve proof outputs on disk")
    p.add_argument("--resume-papers",action="store_true",help="Reuse an independent edition only if all paper inputs, compiler, archive, bibliography and PDF still match")
    p.add_argument("--reuse-replay",type=Path,metavar="WORK_DIRECTORY",help="Reuse matching journals from a previous trusted, independently run local rebuild")
    p.add_argument("--require-reuse",action="store_true",help="Use an empty destination and demand released journal and closure equality for all modules")
    p.add_argument("--root",type=Path,help="Use a separately located extracted, hash-verified input snapshot")
    p.add_argument("--plan",type=Path,help="JSON array of module names; prerequisites are reconstructed first")
    p.add_argument("--export-replay",type=Path,help="Publish completed object/journal pairs to a trusted local sibling worker")
    p.add_argument("--host-scheduler",action="store_true",help=argparse.SUPPRESS)
    a=p.parse_args();check(not sys.flags.optimize,"Run Python without -O")
    global BASE
    if a.root is not None:BASE=a.root.resolve(strict=True)
    if a.plan:
        check(a.action=="lean" and not a.modules,"Pass either module names or one plan file")
        a.modules=json.loads(a.plan.read_bytes())
        check(isinstance(a.modules,list) and a.modules and all(isinstance(n,str) and re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*",n) for n in a.modules),"Invalid module plan")
    host_slot.active=a.host_scheduler
    check(not a.host_scheduler or a.action=="lean","The fair scheduler applies only to Lean")
    if a.mount:
        import ctypes
        libc=ctypes.CDLL(None,use_errno=True)
        if libc.unshare(0x00020000)!=0:
            raise OSError(ctypes.get_errno(),"Cannot open a private mount namespace; omit --mount to extract the pinned images")
        subprocess.run(["mount","--make-rprivate","/"],check=True)
    m=json.loads((BASE/"SCIENTIFIC_MANIFEST.json").read_bytes());integrity(m,a.action)
    if a.action=="check":return
    if a.action=="regional":
        regional_audits(m)
        return
    check(re.fullmatch(r"replay-work(?:-[A-Za-z0-9_-]+)?",a.work),"Workspace name must start with replay-work")
    work=under(BASE,a.work);work.mkdir(exist_ok=True)
    if a.reuse_replay is not None:
        check(a.action=="lean" and a.reuse_replay.is_dir(),"A previous local proof-replay directory is required")
    if a.require_reuse:check(a.action=="lean" and a.reuse_replay is not None,"This mode requires the independent rebuild directory")
    if a.resume_papers:check(a.action=="papers","The typesetting reuse flag applies only to papers")
    if a.export_replay is not None:
        check(a.action=="lean" and a.export_replay.is_dir() and a.export_replay.resolve()!=work,"Expected a distinct pre-existing sibling workspace")
    if a.action=="lean":prove(m,work,a.modules,a.mount,a.archived_native,a.reuse_replay,a.export_replay,a.require_reuse,a.fast_files)
    else:documents(m,work,a.resume_papers)
if __name__=="__main__":cli()
