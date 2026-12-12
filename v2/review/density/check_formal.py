"""Read the source graph and match the Lean receipts for the low-density result.

Run after a complete build. No producer script is imported. This tests the
local transitive project closure, with the pinned Lean and Mathlib imports
as its library boundary. A receipt is not a substitute for a fresh build.
"""
import argparse,collections,hashlib,json,os,re
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
VERSION='Lean (version 4.21.0, x86_64-unknown-linux-gnu, commit 6741444a63ee, Release)'
NATIVE='Lean.ofReduceBool'
WHITELIST={'propext','Quot.sound','Classical.choice',NATIVE}
ROOTS=['Density.Main','Density.Conversion','Density.Ready','Density.Complete','Tariff.Main']
REQUIRED=['Density.Main','Density.Conversion','Density.Sound','Density.Ready','Density.Complete',
 'Density.Permutation','Density.Round','Density.Signs','Tariff.Main','Tariff.Sound',
 'Tariff.Matching','Tariff.Guarded','Colours.Graph','Balance.Main','Erdos128.Definitions']
REPORTED=['weighted','intensities','physical','simple','original','ordinary']
def check(t,*msg):
    if not t:raise ValueError(msg)
def sha(x):return hashlib.sha256(x).hexdigest()
def digest(p):
    with open(p,'rb')as f:
        h=hashlib.sha256()
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
        return h.hexdigest()
def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()
def perform(src,build):
    done={};busy=set();all_data={};ext=set();warnings=[];output={}
    data_size=0
    by_group={}
    def audit(n):
        nonlocal data_size
        if n in done:return done[n]['key']
        check(n not in busy and re.fullmatch(r'\w+(?:\.\w+)*',n),'module name or cycle',n)
        rel=Path(*n.split('.'))
        p=src/rel.with_suffix('.lean')
        if not p.is_file():
            check(n.startswith(('Lean.','Mathlib.')),'missing project import',n)
            ext.add(n)
            return VERSION
        busy.add(n)
        raw=p.read_bytes()
        z=raw.decode('utf-8-sig')
        body=re.sub(r'--.*|/-[\s\S]*?-/',' ',z)
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|implemented_by|extern|trustCompiler|ofReduceBool)\b',body),'disallowed syntax',n)
        deps={k:audit(k)for k in re.findall(r'^[ \t]*(?:public +)?import +([\w.]+)',body,re.M)}
        data={}
        for d in re.findall(r'"(data/[\w./-]+)"',body):
            check('..'not in d,'unsafe input path',n)
            if d not in all_data:
                all_data[d]=digest(src/d);data_size+=(src/d).stat().st_size
            data[d]=all_data[d]
        rec=json.loads((build/'receipts'/(n+'.json')).read_bytes())
        check(rec['ok']is True and rec['module']==n and rec['threads']==1 and
            rec['exit']==0 and 0<rec['seconds']<=60 and rec['version']==VERSION,'build',n)
        check(rec['dependencies']==deps and rec['inputs']==data,'input dependency',n)
        key=sha(json.dumps([VERSION,sha(raw),deps,data],sort_keys=True).encode())
        check(rec['key']==key and rec['source']==sha(raw),'key',n)
        obj=digest(build/'obj'/rel.with_suffix('.olean'))
        check(obj==rec['object'],'object',n)
        log=rec['output']
        check('sorry' not in log and 'declaration uses' not in log,'unproved',n)
        if 'warning:'in log:warnings.append(n)
        typed=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
        noax=log.count('does not depend on any axioms')
        prints=len(re.findall(r'^\s*#print\s+axioms\s+',body,re.M))
        check(prints==noax+len(typed),'missing axiom report',n,prints,noax+len(typed))
        flags={w.strip()for g in typed for w in g.split(',')if w.strip()}
        check(flags<=WHITELIST and sorted(flags)==rec['axioms'],'axioms',n,flags)
        invokes=len(re.findall(r'\bnative_decide\b',body))
        nt=sum(NATIVE in a for a in typed)
        done[n]=dict(key=key,source=sha(raw),object=obj,prints=prints,native_reports=nt,
                     native_calls=invokes)
        d=by_group.setdefault(n.split('.')[0],collections.Counter())
        d.update(modules=1,prints=prints,compiled_calls=invokes,compiled_reports=nt,
                 compiled_call_files=int(invokes>0),compiled_report_files=int(nt>0))
        if n in ROOTS:output[n]=log
        busy.remove(n)
        return key
    roots={n:audit(n)for n in ROOTS}
    check(len(done)==441,'closure',len(done))
    check(all(k in done for k in REQUIRED),'missing subproof',set(REQUIRED)-set(done))
    text=''.join(output.values())
    for name in REPORTED:
        check("'L128.Density."+name+"' depends on axioms:" in text,'missing terminal report',name)
    for bridge in ('L128.Density.Kit.threshold_actual','L128.Density.Kit.scaled',
                   'L128.Density.Kit.discrete','L128.Density.Data.checked',
                   'L128.Density.Data.all_negative','L128.Tariff.rates_valid'):
        check("'"+bridge+"' depends on axioms:" in text,'bridge',bridge)
    for name in REPORTED:
        check(re.search(r'^L128\.Density\.'+name+r'(?:\.\{u\})? ',text,re.M),'missing type check',name)
    return dict(status='PASS',version=VERSION,roots=roots,library_boundary=sorted(ext),
        files_sha256=sha(canonical(done)),data_sha256=sha(canonical(all_data)),
        data_files=len(all_data),data_bytes=data_size,diagnostic_modules=sorted(warnings),
        by_directory=by_group,project_total=sum(by_group.values(),collections.Counter()),
        terminal_logs=output)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',required=True,type=Path)
    parser.add_argument('--build',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    receipt=perform(args.source,args.build)
    raw=(json.dumps(receipt,sort_keys=True,indent=2,ensure_ascii=False)+'\n').encode()
    args.output.write_bytes(raw)
    print(receipt['project_total'],receipt['status'],sha(raw))
if __name__=='__main__':main()
