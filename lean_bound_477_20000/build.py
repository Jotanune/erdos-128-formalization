"""Compile the 33 fixed sign modules and their conjunction, with one Lean thread.

This verifies concrete price signs. It does not prove a graph-to-row theorem.
"""
import argparse,hashlib,json,os,re,shutil,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def build(lean,stdlib):
    lean=Path(shutil.which(lean) or lean).resolve()
    m=json.loads((ROOT/'certificate-map.json').read_bytes())
    out=ROOT/'.build';out.mkdir(exist_ok=True)
    env=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    env['LEAN_SYSROOT']=str(lean.parents[1])
    env['LD_LIBRARY_PATH']=str(lean.parents[1]/'lib/lean')+os.pathsep+env.get('LD_LIBRARY_PATH','')
    paths=[str(out)]
    if stdlib:paths.append(str(Path(stdlib).resolve()))
    env['LEAN_PATH']=os.pathsep.join(paths)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,env=env,text=True).strip()
    if 'version 4.21.0,' not in version:raise ValueError(version)
    results=[]
    for name in [*m['modules'],'AllSigns']:
        source=ROOT/(name+'.lean')
        if sha(source)!=m['source_sha256'][name]:raise ValueError('source changed: '+name)
        t=time.perf_counter()
        p=subprocess.run([lean,'-j','1','-DwarningAsError=true','-o',str(out/(name+'.olean')),str(source)],cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=60)
        elapsed=time.perf_counter()-t
        (out/(name+'.log')).write_text(p.stdout,encoding='utf-8')
        found=re.findall(r'depends on axioms: \[(.*?)\]',p.stdout,re.S)
        axioms={a.strip() for line in found for a in line.split(',') if a.strip()}
        if p.returncode or not found or not axioms <= {'propext','Quot.sound','Classical.choice'}:
            raise ValueError(f'{name}: compiler or axiom check failed: {p.stdout}')
        rec=dict(module=name,source_sha256=sha(source),olean_sha256=sha(out/(name+'.olean')),seconds=elapsed,threads=1,timeout=60,output=p.stdout)
        (out/(name+'.json')).write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
        results.append(rec)
        print(name,round(elapsed,3),flush=True)
    report=dict(result='PASS',scope='33 concrete sign instances and conjunction only; physical graph-to-row bridge incomplete',lean=version,full_graph_to_certificate_lean=False,modules=results)
    (out/'fresh-compilation.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print('PASS: all fixed sign instances and conjunction; no native evaluation axiom',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',default='lean');p.add_argument('--stdlib')
    a=p.parse_args();build(a.lean,a.stdlib)
