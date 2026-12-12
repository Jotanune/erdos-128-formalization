"""Independent term-graph check on the one-third paper's separate build."""
from pathlib import Path
import argparse, os, re, hashlib, json, runpy
from collections import Counter
import sys, subprocess
lib=runpy.run_path(str(Path(__file__).with_name('audit_closure.py')))
need,sha,emit,graph,analyze=[lib[x] for x in ('need','digest','emit','graph','analyze')]
parser=argparse.ArgumentParser()
parser.add_argument('source',type=Path)
parser.add_argument('run',type=Path)
parser.add_argument('out',type=Path)
a=parser.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
def read(p):return json.loads(p.read_bytes())
spec=read(a.source/'inputs.json')
ref=read(a.source/'verification/rebuild.json')
roots=read(a.source/'verification/receipts.json')['kernel']
need(len(roots)==296 and len(ref)==len(spec['modules'])==601,'scope')
obs=Counter()
modules,printed={},{}
for name,row in spec['modules'].items():
    f=a.source/row['path']
    body=f.read_text(encoding="utf-8-sig")
    log=read(a.run/'receipts'/(name+'.json'))
    imports={i:modules[i] for i in row['imports'] if i in modules}
    key=hashlib.sha256(json.dumps([lib['VERSION'],spec['mathlib'],row['source'],imports],sort_keys=True).encode()).hexdigest()
    need(sha(f)==row['source']==log['source'] and imports==log['imports'] and log['key']==key,name)
    need(log['version']==lib['VERSION'] and log['threads']==1 and log['ok'] and log['exit']==0,name)
    need(0<log['seconds']<=60 and 'sorryAx' not in log['output'],name)
    need(sha(a.run/'objects'/(name+'.olean'))==log['olean']==ref[name]['olean'],name)
    modules[name]=log['olean']
    obs[name]=len(re.findall(r'\bnative_decide\b',body))
    for m in lib['PRINT'].finditer(log['output']):
        ax=lib['axes'](m[2])
        need(set(ax)<=lib['ALLOWED'],(name,m[1],ax))
        if m[1] in printed:need(ax==printed[m[1]][0],m[1])
        printed[m[1]]=(ax,m[0],name)
ext=Path(os.environ.get('HEX_SOURCE',str(a.source.parent/'hex_extension')))
extra=Path(os.environ.get('HEX_BUILD',str(a.run.parent/'one-third-finite')))
subprocess.run([sys.executable,'-I','-S','-B',str(ext/'verify.py'),'--base',str(a.source)],check=True,timeout=300)
extraSpec=read(ext/'inputs.json')
extraRef=read(ext/'verification/rebuild.json')
extraRoots=read(ext/'verification/observations.json')
need(len(extraSpec['modules'])==len(extraRef)==35 and len(extraRoots)==153,'supplement scope')
need(set(roots).isdisjoint(extraRoots) and extraSpec['mathlib']==spec['mathlib'],'joint scope')
for name,row in extraSpec['modules'].items():
    f=ext/'src'/(name+'.lean')
    log=read(extra/'receipts'/(name+'.json'))
    imports={i:modules[i] for i in row['imports']}
    key=hashlib.sha256(json.dumps([lib['VERSION'],spec['mathlib'],row['source'],imports],sort_keys=True).encode()).hexdigest()
    need(name not in modules and log['module']==name and log['version']==lib['VERSION'],name)
    need(sha(f)==row['source']==log['source'] and imports==log['imports'] and log['key']==key,name)
    need(log['threads']==1 and log['ok'] and log['exit']==0 and log['timeout']==59 and 0<log['seconds']<60,name)
    need(log['output']==extraRef[name]['output'] and 'sorryAx' not in log['output'],name)
    need(sha(extra/'objects'/(name+'.olean'))==log['olean']==extraRef[name]['olean'],name)
    modules[name]=log['olean']
    obs[name]=len(re.findall(r'\bnative_decide\b',f.read_text(encoding="utf-8")))
    seen=[]
    for m in lib['PRINT'].finditer(log['output']):
        ax=lib['axes'](m[2])
        need(set(ax)<=lib['FOUNDATION'] and ax==sorted(extraRoots[m[1]]),(name,m[1],ax))
        if m[1] in printed:need(ax==printed[m[1]][0],m[1])
        printed[m[1]]=(ax,m[0],name)
        seen.append(m[1])
    need(seen==row['observed'],name)
roots.update(extraRoots)
need(len(roots)==449 and len(modules)==636,'joint sizes')
for x,axes in roots.items():
    need(x in printed and printed[x][0]==sorted(axes) and set(axes)<=lib['FOUNDATION'],x)
g,mod,knd=graph(modules,a.out,os.pathsep.join(str(p/'objects') for p in (a.run,extra)))
s=analyze(g,mod,knd,modules,printed,obs,sorted(roots),a.out)
s.update(third_edition_proofs=len(roots),lean=lib['VERSION'],source_modules=len(modules))
emit(a.out/'summary.json',s)
print({k:v for k,v in s.items() if k not in ('roots_checked','compiled_direct_by_project_module')})
