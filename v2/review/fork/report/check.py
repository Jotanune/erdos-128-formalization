"""Recheck the receipts for the proof of the branch prices.

Usage: python -I -S -B check.py <formal> [<object-and-receipt-root>]
Run after compiling Fork.Main from the archive. To avoid overwriting the
archived receipts this checker prints a JSON report to stdout.
"""
from pathlib import Path
import hashlib, json, re, sys

if not __debug__: raise RuntimeError("Enable assertions")
sha=lambda b:hashlib.sha256(b).hexdigest()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check(condition,*args):
    if not condition:raise ValueError(args)
def main(p,obj):
    ver='Lean (version 4.21.0, x86_64-unknown-linux-gnu, commit 6741444a63ee, Release)'
    trusted={'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'}
    external={'Mathlib','Lean','Init','Std','Batteries','Aesop','Qq'}
    src=p/'src'
    seen={}
    groups={}
    uses=[]
    records={}
    def read(mod):
        check(re.fullmatch(r'[\w.]+',mod),mod)
        if mod in seen:return seen[mod]
        rel=Path(*mod.split('.'))
        path=src/rel.with_suffix('.lean')
        if not path.exists():
            check(mod.split('.')[0]in external,mod)
            return ver
        raw=path.read_bytes()
        s=raw.decode('utf-8-sig')
        deps={k:read(k)for k in re.findall(r'^(?:public )?import +([\w.]+)',s,re.M)}
        files={x:digest(src/x) for x in re.findall(r'(?<!\w)\w+%\s+"(data/[\w/.-]+)"',s)}
        key=sha(json.dumps([ver,sha(raw),deps,files],sort_keys=True).encode())
        receipt=obj/'receipts'/(mod+'.json')
        x=json.loads(receipt.read_bytes())
        check(x['module']==mod and x['key']==key and x['dependencies']==deps and x['inputs']==files,mod,'inputs')
        check(x['source']==sha(raw) and x['object']==digest(obj/'obj'/rel.with_suffix('.olean')),mod,'hash')
        check(x['version']==ver and x['ok'] and x['exit']==0 and x['threads']==1 and x['seconds']<60,mod,'build')
        axes={a.strip()for parts in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',x['output'])for a in parts.split(',')if a.strip()}
        check(set(x['axioms'])==axes and axes<=trusted and 'sorryAx' not in x['output'],mod,'axioms')
        clean=re.sub(r'/-(.*?)-/|--[^\n]*','',s,flags=re.S)
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom)\b',clean),mod,'source')
        if mod.startswith('Fork.'):
            if re.search(r'\bnative_decide\b',clean):
                check(mod.startswith(('Fork.Chains.','Fork.Joints.')),mod,'unexpected compiled computation')
                uses.append(mod)
            check(not re.search(r'\b(unsafe|partial)\b',clean),mod,'source')
            groups[mod]=x
        records[mod]=dict(key=key,source=sha(raw),axioms=sorted(axes))
        seen[mod]=key
        return key
    read('Fork.Main')
    allmods={'.'.join(f.relative_to(src).with_suffix('').parts)for f in (src/'Fork').rglob('*.lean')}
    check(set(groups)==allmods,allmods-set(groups))
    data={name:h for x in groups.values()for name,h in x['inputs'].items()}
    check(set(data)=={f.relative_to(src).as_posix()for f in (src/'data/fork').glob('*.bin')},'binary sources')
    check('L128.Bound23.Price.Fork.prices' in groups['Fork.Main']['output'],'theorem')
    check('L128.Bound23.Price.Fork.lengths' in groups['Fork.Main']['output'],'inventory')
    check(len(uses)==58 and len(data)==58,'payload count')
    result=dict(version=ver,entry='Fork.Main',closure=records,receipts=groups,compiled_batches=uses,
        emitters={f.name:digest(f) for f in p.glob('emit_fork_*.py')},
        bytes=sum((src/x).stat().st_size for x in data),peak_seconds=max(q['seconds']for q in groups.values()),
        total_seconds=round(sum(q['seconds']for q in groups.values()),6))
    print(json.dumps(result,sort_keys=True,ensure_ascii=True,indent=2))

if __name__=='__main__':main(Path(sys.argv[1]),Path(sys.argv[2]if len(sys.argv)>2 else sys.argv[1]))
