"""Offline change planning and receipt of a separately reviewed release. No network or promotion."""
import argparse, hashlib, json, re, shutil, unicodedata
from pathlib import Path, PurePosixPath
from fractions import Fraction

ROOT=Path(__file__).resolve().parents[1]
def need(t,s):
    if not t: raise ValueError(s)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def decode(raw):
    def pairs(xs):
        need(len(dict(xs))==len(xs),'duplicate key')
        return dict(xs)
    return json.loads(raw,object_pairs_hook=pairs)
def read(p):return decode(p.read_bytes())
def named(root,n):
    rel=PurePosixPath(n)
    need(str(rel)==n and not rel.is_absolute() and '..' not in rel.parts and
         re.fullmatch(r'[\w./-]+',n) and n not in ('.','..'),'path')
    p=root/rel
    need(p.resolve().is_relative_to(root) and not p.is_symlink() and p.is_file(),n)
    return p
def graph():
    return read(ROOT/'v2/reference/closure.json')
def affected(d,changes):
    rev={}
    for n,r in d.items():
        for k in list(d.keys() & r['dependencies'].keys())+list(r['inputs']):
            rev.setdefault(k,set()).add(n)
    need(set(changes)<=(set(d)|set(rev)),'unrecognised input or module')
    seen=set()
    todo=list(changes)
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n)
        todo.extend(rev.get(n,()))
    return sorted(seen & d.keys())
def plan(changes):
    d=graph()
    work=affected(d,changes)
    print(json.dumps(dict(changed=changes,rebuild=work,possible_reuse=len(d)-len(work),
                          scope='published import graph only; new imports require a fresh graph'),indent=2))
def identity(value):
    return ' '.join(unicodedata.normalize('NFKC',value).casefold().split())
def compiler_record(r):
    need(r.get('ok',True) is True and type(r['exit']) is int and r['exit']==0 and
         type(r['threads']) is int and r['threads']==1 and type(r['seconds']) in (int,float) and 0<r['seconds']<=60,'compiler receipt')
    for h in [r['object'],r['source'],r['key'],*r['inputs'].values()]:
        need(isinstance(h,str) and re.fullmatch('[a-f0-9]{64}',h),'invalid receipt digest')
def receive(manifest,pin,bundle,out):
    need(re.fullmatch('[a-f0-9]{64}',pin),'independent review digest required')
    raw=manifest.read_bytes()
    need(hashlib.sha256(raw).hexdigest()==pin,'review digest')
    m=decode(raw)
    need(m['decision']=='accepted' and m['scope']=='finite-weighted-triangle-free' and
         m['relation']=='<' and identity(m['author'])!=identity(m['reviewer']) and all(x.strip() for x in
         (m['author'],m['reviewer'])),'scope or reviewer')
    need(re.fullmatch('[1-9][0-9]*/[1-9][0-9]*',m['bound']) and 0<Fraction(m['bound'])<1,'bound')
    roles={'certificate','replay','replay_log','principal','closure','proof','review','paper_en','paper_es'}
    need(set(m['artifacts'])==roles,'roles')
    paths={}
    for key,entry in m['artifacts'].items():
        p=named(bundle,entry['path'])
        need(digest(p)==entry['sha256'] and p.stat().st_size>0,key)
        paths[key]=p
    need(len(set(paths.values()))==len(roles),'multiple roles')
    rec=read(paths['replay'])
    need(type(rec['exit']) is int and rec['exit']==0 and rec.get('ok',True) is True and rec['readers'] and rec['archive']==digest(paths['certificate'])
         and rec['replay_sha256']==digest(paths['replay_log']),'rational replay')
    proof=paths['proof'].read_text('utf-8')
    need(all(m['bound'] in paths[k].read_text('utf-8') for k in ('paper_en','paper_es','review')), 'bound differs from text')
    need('<'+m['bound'] in re.sub(r'\s+','',proof.split('theorem original ',1)[-1].split(':= by',1)[0]),'unexpected theorem spelling')
    need('PASS exact certificate replay for beta < '+m['bound']+',' in paths['replay_log'].read_text('utf-8'),'unexpected replay scope')
    claims=read(paths['principal'])
    need(set(m['claims'])=={'weighted','finite_strict','finite_weak'},'required interfaces')
    need(len(set(m['claims'].values()))==3,'distinct interfaces')
    for role,n in m['claims'].items():
        suffix='original' if role=='weighted' else role
        need(n.endswith('.'+suffix) and 'theorem '+suffix+' ' in proof,'interface '+role)
        need(n in claims and n in claims[n]['literal'] and set(claims[n]['axioms'])<=
             {'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'},'principal '+n)
    d=read(paths['closure'])
    lean=read(ROOT/'v2/reference/summary.json')['lean']
    old=graph()
    need(d[m['module']]['source']==digest(paths['proof']),'final source')
    done=set()
    active=set()
    def visit(n):
        if n in done:return
        need(n not in active,'import cycle')
        active.add(n)
        r=d[n]
        compiler_record(r)
        for k,h in r['dependencies'].items():
            if k in d:
                visit(k)
                need(h==d[k]['key'],k)
            else:need(h==lean and k.split('.')[0] in ('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq'),k)
        data=[lean,r['source'],r['dependencies'],r['inputs']]
        need(hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()==r['key'],n)
        active.remove(n)
        done.add(n)
    for n in d:visit(n)
    same=sorted(n for n,v in d.items() if old.get(n,{}).get('key')==v['key'] and old[n]['object']==v['object'])
    out=out.resolve()
    need(not out.is_relative_to(ROOT) and not out.is_relative_to(bundle),'choose a fresh external directory')
    out.mkdir(parents=True,exist_ok=False)
    for k,p in paths.items():
        dest=out/(k+p.suffix)
        with p.open('rb') as f,dest.open('xb') as g:shutil.copyfileobj(f,g)
        need(digest(dest)==m['artifacts'][k]['sha256'],k)
    (out/'approval.json').write_bytes(raw)
    for lang,text in [('en','Strict weighted bound for triangle-free graphs'),('es','Cota estricta ponderada para grafos sin triángulos')]:
        (out/('result.'+lang+'.md')).write_text(text+' $\\beta < '+m['bound']+'$.\n',encoding='utf-8')
    result={'status':'staged only','approval_sha256':pin,'reuse_candidates':same,'changed':sorted(d.keys()-set(same)),
            'sha256':{p.name:digest(p) for p in out.iterdir()}}
    (out/'intake.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(len(same),'matching module and object keys;',len(d)-len(same),'changed. No publication.')
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    sub=a.add_subparsers(dest='operation',required=True)
    t=sub.add_parser('plan')
    t.add_argument('changes',nargs='*')
    t=sub.add_parser('receive')
    t.add_argument('approval',type=Path)
    t.add_argument('sha256')
    t.add_argument('bundle',type=Path)
    t.add_argument('out',type=Path)
    q=a.parse_args()
    if q.operation=='plan':plan(q.changes)
    else:receive(q.approval,q.sha256,q.bundle.resolve(strict=True),q.out)
