"""Audit local proof objects from clean compilation and the constants that they use.
No network, package manager or solver. Run through replay.sh --audit.
"""
import argparse, csv, gzip, hashlib, json, os, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path

here=Path(__file__).resolve().parents[1]
src=here/'src'
build=Path(os.environ.get('ERDOS_OUTPUT',here)).resolve()
VERSION='Lean (version 4.21.0, x86_64-unknown-linux-gnu, commit 6741444a63ee, Release)'
NATIVE='Lean.ofReduceBool'
COMPILER='Lean.trustCompiler'
FOUNDATION={'propext','Quot.sound','Classical.choice'}
ALLOWED=FOUNDATION|{NATIVE}
LIBS=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq')
PRINT=re.compile(r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
def need(ok,key):
    if not ok:raise RuntimeError(key)
def sha(x):return hashlib.sha256(x).hexdigest()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def emit(p,z):
    p.write_bytes((json.dumps(z,sort_keys=True,ensure_ascii=False,indent=2)+'\n').encode())
def zipped(p,b):
    with p.open('wb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=7) as g:
        g.write(b)
def axes(s):return sorted({q.strip()for q in (s or '').split(',') if q.strip()})

def preflight(roots):
    catalog,printed,observed,data={}, {},Counter(),{}
    def visit(name):
        need(re.fullmatch(r'[\w.]+',name),name)
        if name in catalog:return catalog[name]['key']
        p=Path(*name.split('.'))
        full=src/p.with_suffix('.lean')
        if not full.exists():
            need(name.split('.')[0] in LIBS,('missing source',name))
            return VERSION
        raw=full.read_bytes()
        t=raw.decode('utf-8-sig')
        deps={m:visit(m) for m in re.findall(r'^(?:public )?import +([\w.]+)',t,re.M)}
        files={x:digest(src/x) for x in re.findall(r'(?<!\w)\w+%\s+"(data/[\w/.-]+)"',t)}
        data.update(files)
        h=sha(json.dumps([VERSION,sha(raw),deps,files],sort_keys=True).encode())
        receipt=build/'receipts'/(name+'.json')
        note=json.loads(receipt.read_bytes())
        need(note['module']==name and note['source']==sha(raw) and note['key']==h,('source or closure changed',name))
        need(note['dependencies']==deps and note['inputs']==files and note['version']==VERSION,name)
        need(note['threads']==1 and note['exit']==0 and note['ok'] and 0<note['seconds']<=60,name)
        obj=build/'obj'/p.with_suffix('.olean')
        need(digest(obj)==note['object'],('object changed',name))
        need(not re.search(r'\b(sorryAx|admit|sorry)\b|^\s*(?:unsafe\s+)?axiom\s',t,re.M),('forbidden input',name))
        need('declaration uses' not in note['output'] and 'sorryAx' not in note['output'],name)
        seen=set()
        for m in PRINT.finditer(note['output']):
            a=axes(m[2])
            need(set(a)<=ALLOWED,(m[1],a))
            if m[1] in printed:need(a==printed[m[1]][0],m[1])
            printed[m[1]]=(a,m[0],name)
            seen.update(a)
        need(sorted(seen)==note['axioms'],('incomplete print parse',name,sorted(seen),note['axioms']))
        observed[name]=len(re.findall(r'\bnative_decide\b',t))
        catalog[name]={k:note[k]for k in ('key','source','object','dependencies','inputs','threads','seconds','exit')}
        return h
    for name in roots:
        visit(name)
        need(name in catalog,('not a project root',name))
    return catalog,printed,observed,data

def graph(modules,out,objects=None):
    listing=out/'modules.txt'
    tmp=out/'graph.tsv'
    listing.write_bytes((''.join(x+'\n' for x in sorted(modules))).encode())
    if modules:
        lean=os.environ['LEAN_EXE']
        env=dict(os.environ,LEAN_PATH=str(objects or build/'obj')+':'+os.environ['MATHLIB_PATH'])
        env.setdefault('LEAN_SYSROOT',str(Path(lean).resolve().parents[1]))
        subprocess.run([lean,'-s65536','-j','1','--run',str(here/'tools/Depend.lean'),str(listing),str(tmp)],
                       check=True,timeout=59,env=env)
    stubs=Path(str(tmp)+'.stubs').read_text(encoding="utf-8").splitlines()
    stubs=sorted(set(stubs))
    graph,mod,kinds={}, {},{}
    for line in tmp.read_text(encoding="utf-8").splitlines():
        x,m,k,a,*deps=line.split('\t')
        need(x and x not in graph and a=='safe',('duplicate or unsafe dependency',x,m,k,a))
        graph[x]=sorted(set(deps))
        mod[x]=m
        kinds[x]=k
    need(len(graph)>0,'empty graph')
    for s in stubs:
        m,x=s.split('\t')
        need(m in modules and x not in graph,('reachable compiler stub',m,x))
    roots=sorted(Path(str(tmp)+'.roots').read_text(encoding="utf-8").splitlines())
    need(len(roots)==len(set(roots)) and roots,'missing proof origins')
    for row in roots:
        m,x,o=row.split('\t')
        need(m in modules and kinds[x]=='thm' and mod[x]==o,('origin mismatch',m,x,o))
    (out/'proof-origins.tsv').write_bytes((''.join(s+'\n' for s in roots)).encode())
    for k,deps in graph.items():
        for d in deps:need(d in graph,('missing declaration',k,d))
    zipped(out/'proof-graph.tsv.gz',(''.join('\t'.join([x,mod[x],kinds[x],*graph[x]])+'\n' for x in sorted(graph))).encode())
    (out/'unreachable-compiler-stubs.tsv').write_bytes((''.join(s+'\n' for s in stubs)).encode())
    return graph,mod,kinds

def reach(g,starts,stop=()):
    todo=list(starts)
    visited=set()
    while todo:
        n=todo.pop()
        if n in visited:continue
        visited.add(n)
        if n not in stop:todo.extend(g[n])
    return visited

def analyze(g,mod,kind,modules,printed,observed,require,out):
    need("sorryAx" not in g, "reachable placeholder")
    raw={x for x in g if kind[x]=='axiom'}
    need(raw<=ALLOWED|{COMPILER},('unexpected foundational assumptions',raw))
    incoming=defaultdict(list)
    for x,ds in g.items():
        for d in ds:incoming[d].append(x)
    if COMPILER in raw:
        # A declaration with axiomInfo is the end of a #print axioms path.
        # Also check *below* that boundary, traversing the type of the axiom.
        need(set(incoming[COMPILER])=={'Lean.reduceBool'} and set(incoming['Lean.reduceBool'])=={NATIVE},
             'unexpected path to compiler trust')
    flags=defaultdict(set)
    for ax in raw-{COMPILER}:
        for x in reach(incoming,[ax],raw-{ax}):
            if x not in raw or x==ax:flags[x].add(ax)
    local={x for x in g if kind[x]=='thm' and mod[x]in modules}
    need(local, 'no local proof roots')
    need(reach(g,local,raw)&raw<=ALLOWED,'unsafe axiom at a proof boundary')
    direct=Counter(mod[x] for x in incoming[NATIVE] if mod[x]in modules)
    need(direct==observed,('compiled evaluation counts differ by module',direct-observed,observed-direct))
    for x,(a,_,m) in printed.items():
        # Some files print data declarations or definitions as well.
        if x in g:need(sorted(flags[x])==a,('dependency mismatch',x,flags[x],a))
    all_rows=[]
    for x in sorted(local):
        all_rows.append([x,mod[x],','.join(sorted(flags[x])),int(NATIVE in g[x])])
    with (out/'local-proofs.tsv').open('w',encoding='utf-8',newline='')as f:
        t=csv.writer(f,delimiter='\t',lineterminator='\n')
        t.writerow(['declaration','module','axioms','direct_native'])
        t.writerows(all_rows)
    (out/'print-axioms.txt').write_bytes((''.join(printed[x][1]+'\n'for x in sorted(printed))).encode())
    claims={}
    for x in require:
        need(x in printed and x in local,('principal theorem missing or not printed',x))
        r=reach(g,[x],raw)
        need((r&raw)==flags[x],('unmatched direct reachability',x))
        local_proof=r&local
        compiled=sorted(y for y in r if NATIVE in g[y])
        claims[x]=dict(axioms=sorted(flags[x]),literal=printed[x][1],module=mod[x],local_proof_terms=len(local_proof),
                       local_modules=sorted({mod[y] for y in r if mod[y]in modules}),direct_compiled_checks=compiled,
                       reachable_constants=len(r))
    emit(out/'principal.json',claims)
    origins=(out/'proof-origins.tsv').read_text(encoding="utf-8").splitlines()
    return dict(unique_constants=len(g),project_theorem_constants=len(local),printed_names=len(printed),
        local_theorem_occurrences=len(origins),shared_identical_terms=sum(m!=o for m,x,o in (s.split('\t')for s in origins)),
        printed_names_matched_in_proof_graph=len(printed.keys() & g.keys()),full_graph_axioms=sorted(raw),
        compiled_direct_by_project_module=dict(sorted(direct.items())),compiled_direct_project_count=sum(direct.values()),
        compiled_project_modules=len(direct),project_theorem_constants_reaching_compiler=sum(NATIVE in flags[x] for x in local),
        found_only_below_axiom=[COMPILER]if COMPILER in raw else [],external_compiled_direct=sorted(x for x in incoming[NATIVE] if mod[x]not in modules),
        roots_checked=require)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('roots',nargs='+')
    a.add_argument('--require',action='append',default=[])
    a.add_argument('--out',type=Path,default=build/'audit')
    options=a.parse_args()
    out=options.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    mods,printed,observed,data=preflight(options.roots)
    emit(out/'closure.json',mods)
    emit(out/'data.json',data)
    g,mod,kind=graph(mods,out)
    summary=analyze(g,mod,kind,mods,printed,observed,options.require,out)
    summary.update(lean=VERSION,roots=options.roots,modules=len(mods),attachments=len(data),
                   max_module_seconds=max(x['seconds'] for x in mods.values()),aggregate_seconds=round(sum(x['seconds']for x in mods.values()),5))
    emit(out/'summary.json',summary)
    print({k:v for k,v in summary.items()if k!='compiled_direct_by_project_module'})
if __name__=='__main__':main()
