"""Independent check of recorded declaration graphs in an installed release.
This is a portable data cross-check. The Lean extractor itself is rerun by rebuild.py --audit.
"""
from pathlib import Path
from collections import Counter, defaultdict
import io, csv, gzip, hashlib, json, os, re, sys

V2=Path(__file__).resolve().parents[1]
def need(ok,key):
    if not ok: raise ValueError(key)
def read(p):return json.loads(Path(p).read_bytes())
def walk(arcs,starts,boundary):
    found=set()
    todo=list(starts)
    while todo:
        n=todo.pop()
        if n in found:continue
        found.add(n)
        if n not in boundary:todo.extend(arcs[n])
    return found
def check(area,ref,folder):
    summary=read(ref/'summary.json')
    modules=set((ref/'modules.txt').read_text(encoding='utf-8').splitlines())
    need(len(modules)==summary.get('modules',summary.get('source_modules')),area)
    edges={}
    back=defaultdict(set)
    origin={}
    local=set()
    raw=set()
    compiler='Lean.trustCompiler'
    native='Lean.ofReduceBool'
    standard={'propext','Quot.sound','Classical.choice'}
    proof=folder/'proof-graph.tsv.gz'
    h=hashlib.sha256()
    with gzip.open(proof,'rb')as stream:
        for line in stream:
            h.update(line)
            name,mod,kind,*ds=line.rstrip(b'\n').decode('utf-8').split('\t')
            need(name not in origin and sorted(set(ds))==ds,name)
            origin[name]=mod
            edges[name]=ds
            for d in ds:back[d].add(name)
            if kind=='thm' and mod in modules:local.add(name)
            if kind=='axiom':raw.add(name)
    need(h.hexdigest()==(ref/'graph.sha256').read_text(encoding='utf-8').split()[0],'expanded graph')
    need(len(edges)==summary['unique_constants'] and len(local)==summary['project_theorem_constants'],area)
    need(walk(edges,local,set())==set(edges),'extraneous dependency')
    need(raw<=standard|{compiler,native} and raw==set(summary['full_graph_axioms']),'unknown axiom')
    if compiler in raw:
        need(back[compiler]=={'Lean.reduceBool'} and back['Lean.reduceBool']=={native},'compiler access')
    need('sorryAx' not in edges and 'sorry' not in edges,'placeholder')
    need(not summary['external_compiled_direct'],'indirect compiled call')
    direct={n for n in edges if native in edges[n]}
    need(all(origin[x] in modules for x in direct),'native caller')
    calls=Counter(origin[x]for x in direct)
    need(dict(calls)==summary['compiled_direct_by_project_module'] and
         len(calls)==summary['compiled_project_modules'] and len(direct)==summary['compiled_direct_project_count'],'compiled totals')
    origins=(ref/'proof-origins.tsv').read_text(encoding='utf-8').splitlines()
    incidence=set()
    for line in origins:
        m,x,o=line.split('\t')
        need(x in local and o==origin[x] and m in modules and (m,x) not in incidence,'proof ownership')
        incidence.add((m,x))
    need({x for m,x in incidence}==local and len(origins)==summary['local_theorem_occurrences'],'proof roots')
    need(len(origins)-len(local)==summary['shared_identical_terms'],'shared proofs')
    with (ref/'unreachable-compiler-stubs.tsv').open(encoding='utf-8')as f:
        for s in f:
            m,n=s.rstrip('\n').split('\t')
            need(m in modules and n not in edges,'reachable unsafe stub')
    flags=defaultdict(set)
    for x in raw:
        for y in walk(back,[x],raw-{x}):
            if y not in raw or x==y:flags[y].add(x)
    need(all(compiler not in flags[x] for x in local),'unexpected compiler route')
    need(sum(native in flags[x] for x in local)==summary['project_theorem_constants_reaching_compiler'],'compiled reach')
    localrows={}
    with (ref/'local-proofs.tsv').open(encoding='utf-8',newline='')as f:
        for r in csv.DictReader(f,delimiter='\t'):
            x=r['declaration']
            need(x not in localrows and r['module']==origin[x] and r['axioms']==','.join(sorted(flags[x]))
                 and int(r['direct_native'])==int(x in direct),x)
            localrows[x]=r
    need(set(localrows)==local,'local table')
    prints=(ref/'print-axioms.txt').read_text(encoding='utf-8')
    report=re.compile(r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    match={}
    for m in report.finditer(prints):
        x=m[1]
        ax={z.strip()for z in (m[2]or'').split(',')if z.strip()}
        need(x not in match and x in origin and flags[x]==ax,x)
        match[x]=m[0]
    need(len(match)==summary['printed_names']==summary['printed_names_matched_in_proof_graph'],'print total')
    claims=read(ref/'principal.json')
    need(set(claims)==set(summary['roots_checked']),'principal names')
    for x,item in claims.items():
        closure=walk(edges,[x],raw)
        need(x in local and item['module']==origin[x] and
             item['literal']==match[x] and set(item['axioms'])==flags[x]==closure&raw and
             item['local_modules']==sorted({origin[y]for y in closure}&modules) and
             item['direct_compiled_checks']==sorted(closure&direct) and
             item['reachable_constants']==len(closure) and item['local_proof_terms']==len(local&closure),x)
        if area=='third':need(flags[x]<=standard,x)
    if area=='combined':
        spec=read(ref/'closure.json')
        need(set(spec)==modules,'module list')
        receipts=folder.parent/'receipts'
        need({p.stem for p in receipts.glob('*.json')}==modules,'receipt set')
        union={}
        for name in sorted(modules):
            obj=read(receipts/(name+'.json'))
            need(obj['ok'] and obj['module']==name and obj['version']==summary['lean']
                 and all(obj[k]==v for k,v in spec[name].items()),name)
            for m in report.finditer(obj['output']):
                need(m[0]==match.get(m[1]),m[1])
                union[m[1]]=m[0]
        need(union==match,'receipt statements')
    else:
        base=read(V2/'third/verification/rebuild.json')
        more=read(V2/'hex_extension/verification/rebuild.json')
        need(len(base)==601 and len(more)==35 and not base.keys()&more.keys() and
             base.keys()|more.keys()==modules,'degree scope')
        expected=read(V2/'third/verification/receipts.json')['kernel']
        extra=read(V2/'hex_extension/verification/observations.json')
        need(len(expected)==296 and len(extra)==153 and len(claims)==449 and
             set(claims)==expected.keys()|extra.keys(),'degree roots')
        union={}
        for name,obj in (base|more).items():
            need(obj['ok'] and obj['module']==name and obj['version']==summary['lean']
                 and obj['exit']==0 and obj['threads']==1 and obj['timeout']==59 and
                 0<obj['seconds']<60,name)
            for m in report.finditer(obj['output']):
                need(m[0]==match.get(m[1]),m[1])
                union[m[1]]=m[0]
        need(union==match,'degree receipt statements')
    print(area,len(edges),'constants,',len(match),'axiom reports,',len(claims),'root closures,',len(direct),'compiled checks')
if __name__=='__main__':
    for area,ref in [('combined','reference'),('third','third-reference')]:
        check(area,V2/ref,V2/'recorded'/area)
