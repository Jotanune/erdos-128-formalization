"""Review the discharge of the two partition assumptions.

python -I -S -B check_selection_build.py <formal> [<root-with-obj-and-receipts>]
See check_appendices.py for the comparison with the article.
"""
from pathlib import Path
import hashlib, json, re, sys

if not __debug__: raise RuntimeError('Assertions required')
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def scan(p,obj):
    expected='Lean (version 4.21.0, x86_64-unknown-linux-gnu, commit 6741444a63ee, Release)'
    trusted={'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'}
    src=p/'src'
    seen={}
    groups={}
    uses=[]
    records={}
    def read(mod):
        if mod in seen:return seen[mod]
        rel=Path(*mod.split('.'))
        path=src/rel.with_suffix('.lean')
        if not path.exists():
            assert mod.split('.')[0]in {'Mathlib','Lean','Init','Std','Batteries','Aesop','Qq'},mod
            return expected
        s=path.read_text(encoding='utf-8-sig')
        deps={k:read(k)for k in re.findall(r'^(?:public )?import +([\w.]+)',s,re.M)}
        files={x:digest(src/x) for x in re.findall(r'(?<!\w)\w+%\s+"(data/[\w/.-]+)"',s)}
        key=hashlib.sha256(json.dumps([expected,digest(path),deps,files],sort_keys=True).encode()).hexdigest()
        x=json.loads((obj/'receipts'/(mod+'.json')).read_bytes())
        assert x['module']==mod and x['key']==key and x['dependencies']==deps and x['inputs']==files,mod
        assert x['source']==digest(path) and x['object']==digest(obj/'obj'/rel.with_suffix('.olean')),mod
        assert x['version']==expected and x['ok'] and x['exit']==0 and x['threads']==1 and x['seconds']<60,mod
        axes={a.strip()for parts in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',x['output'])for a in parts.split(',')if a.strip()}
        assert set(x['axioms'])==axes and axes<=trusted and 'sorryAx' not in x['output'],mod
        clean=re.sub(r'/-(.*?)-/|--[^\n]*','',s,flags=re.S)
        assert not re.search(r'\b(sorry|sorryAx|admit|axiom)\b',clean),mod
        if re.search(r'\bnative_decide\b',clean):uses.append(mod)
        if mod in ('Balance.Two','Balance.Main','Balance.Round','Balance.Selection','Balance.Gram.Main','Balance.Cuts.Main','Selection.Corollaries','Selection.Main'): groups[mod]=x
        records[mod]=dict(key=key,source=x['source'],axioms=sorted(axes))
        seen[mod]=key
        return key
    read('Selection.Corollaries')
    assert all(not q.startswith('Balance.') for q in seen)
    read('Balance.Selection')
    assert set(uses)=={'Balance.Gram.Factored','Balance.Gram.Batch1','Balance.Gram.Batch2'}
    assert set(groups)=={'Balance.Two','Balance.Main','Balance.Round','Balance.Selection','Balance.Gram.Main','Balance.Cuts.Main','Selection.Corollaries','Selection.Main'}
    assert 'Lean.ofReduceBool' not in groups['Balance.Cuts.Main']['axioms']
    assert all('Lean.ofReduceBool' not in groups[q]['axioms']for q in ('Balance.Two','Balance.Round','Selection.Corollaries','Selection.Main'))
    assert all('Lean.ofReduceBool' in groups[q]['axioms']for q in ('Balance.Gram.Main','Balance.Main','Balance.Selection'))
    for thm in ('three','partitions'):
        assert 'L128.Balance.'+thm in groups['Balance.Main']['output']
    for thm in ('selection','linear_selection','cut_selection'):
        assert 'L128.Balance.'+thm in groups['Balance.Selection']['output']
    print(json.dumps(dict(version=expected,receipts=groups,closure=records,compiled_modules=sorted(uses)),
          sort_keys=True,ensure_ascii=True,indent=2))
if __name__=='__main__': scan(Path(sys.argv[1]),Path(sys.argv[2]if len(sys.argv)>2 else sys.argv[1]))
