"""Replay a Lean proof set in a fresh output directory. Invocations are resumable.
A zero status for --audit requires the actual object digests and term graph.
"""
from pathlib import Path
import argparse, os, re, json, subprocess, hashlib, sys, time, runpy
V=Path(__file__).resolve().parents[1]
F=V/'formal'
C=V/'reference'
lib=runpy.run_path(str(V/'tools/verify.py'))
need,sha,read=lib['need'],lib['sha'],lib['read']

def runtime(path):
    book=read(F/'support/extensions.json')
    need(book['lean']=='4.21.0' and book['revision']=='308445d7985027f538e281e18df29ca16ede2ba3','runtime revisions')
    for key in ('toolchain','cache','licenses'):
        for name,h in book[key].items():
            need(sha(path/name)==h,name)
    need(sha(path/'lake-manifest.json')==book['manifest'],'Lake manifest')
    need(sha(F/'support/extensions.sqfs')=='be9dac3111a7efc6808d88e662fcf2a65a808d7d74aee76fa8ed0f9fc37159be','extension layer')
def check(output,third,extra=False):
    reference=read(V/('hex_extension' if extra else 'third')/'verification/rebuild.json' if third else C/'closure.json')
    working=output/('one-third-finite' if extra else 'one-third') if third else output
    objects=working/('objects' if third else 'obj')
    field='olean' if third else 'object'
    found={'.'.join(f.relative_to(objects).with_suffix('').parts) for f in objects.rglob('*.olean')}
    need(found==set(reference),('object set',len(found),len(reference)))
    for mod,expect in reference.items():
        p=objects/Path(*mod.split('.')).with_suffix('.olean')
        receipt=read(working/'receipts'/(mod+'.json'))
        need(receipt['ok'] and receipt['exit']==0 and receipt['threads']==1 and receipt['seconds']<=60,mod)
        need(expect['source']==receipt['source'] and expect['key']==receipt['key'],mod)
        need(expect[field]==sha(p)==receipt[field],mod+' object mismatch')
    print('Byte-identical objects',len(reference),flush=True)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--out',required=True,type=Path,help='Dedicated build directory outside the sources')
    a.add_argument('--runtime',type=Path,default=V.parent/'runtime')
    a.add_argument('--third',action='store_true',help='Use the separate graphon proof set')
    a.add_argument('--hex',action='store_true',help='Compile the finite supplement after --third')
    a.add_argument('--audit',action='store_true',help='After a successful build, audit its proof terms')
    a.add_argument('--local-libraries',action='store_true',help='Use an explicit LEAN_EXE and MATHLIB_PATH without mounts')
    arg=a.parse_args()
    out=arg.out.resolve()
    need(not out.is_relative_to(V) and not V.is_relative_to(out),'Choose a separate output directory')
    out.mkdir(parents=True,exist_ok=True)
    env={k:'1' for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS')}
    env.update(PATH=os.environ['PATH'],LANG='C.UTF-8',PYTHONDONTWRITEBYTECODE='1',ERDOS_OUTPUT=str(out))
    if arg.local_libraries:
        for k in ('MATHLIB_PATH','LEAN_EXE','LD_LIBRARY_PATH','LEAN_SYSROOT'):
            if k in os.environ:env[k]=os.environ[k]
        need(all(env.get(k) for k in ('MATHLIB_PATH','LEAN_EXE')),'missing local libraries')
        print('Library overrides selected. You are responsible for library provenance.',flush=True)
    else:
        runtime(arg.runtime.resolve())
        env['ERDOS_RUNTIME']=str(arg.runtime.resolve())
    if arg.hex:
        need(not arg.third and not arg.audit,'Run --hex separately between --third and --third --audit')
        check(out,True)
        cmd=['/bin/bash',str(V/'hex_extension/replay.sh')]
        proc=subprocess.run(cmd,cwd=F,env=env,timeout=2660)
        if proc.returncode:raise SystemExit(proc.returncode)
        check(out,True,True)
        return
    if arg.audit:
        check(out,arg.third)
        if arg.third:check(out,True,True)
    command=['/bin/bash',str(F/'replay.sh')]
    if arg.third:
        command+=['--third-audit' if arg.audit else '--third']
    else:
        d=read(C/'summary.json')
        if arg.audit:command+=['--audit']
        command+=d['roots']
        if arg.audit:
            for n in d['roots_checked']:command.extend(['--require',n])
    proc=subprocess.run(command,cwd=F,env=env,timeout=2660)
    if proc.returncode==75:print('The time slice finished. Repeat the same command to continue.',flush=True)
    if proc.returncode:raise SystemExit(proc.returncode)
    if not arg.audit:
        check(out,arg.third)
        return
    actual=out/('one-third-audit' if arg.third else 'audit')
    expected=V/'third-reference' if arg.third else C
    # Compare expanded graph bytes to avoid dependence on compressor version.
    import gzip
    for name in ('local-proofs.tsv','proof-origins.tsv','print-axioms.txt','principal.json','unreachable-compiler-stubs.tsv'):
        need(sha(actual/name)==sha(expected/name),name)
    with gzip.open(actual/'proof-graph.tsv.gz') as f:
        need(hashlib.file_digest(f,'sha256').hexdigest()==(expected/'graph.sha256').read_text().split()[0],
             'proof terms changed')
    x=read(actual/'summary.json')
    y=read(expected/'summary.json')
    for d in (x,y):
        for k in ('aggregate_seconds','max_module_seconds'):d.pop(k,None)
    need(x==y,'audit summary differs')
    print('Membership, axiom paths, literal reports and proof graph agree.')
if __name__=='__main__':main()
