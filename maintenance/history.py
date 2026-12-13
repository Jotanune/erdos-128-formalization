"""Classify unresolved historical references and test the BCL inventory without executing it."""
import argparse, collections, hashlib, json, subprocess
from pathlib import Path

BASE='d26e5a482204e59e8509d5843cd43778425c6415'
INDEX=Path('maintenance/pending-links.json')
HYB='current_release/HYBRID_ERIKSSON_GLOBAL/'
DIR=HYB+'margin/closure489/'
PDF='frc6_BCL2103.14179.pdf'
PNG='frc6_BCLpage4.png'
EXT='https://raw.githubusercontent.com/lluiseriksson/erdos128-matching-intersection/b4e09ef25b7f0998e0ae1c01c39f795f07902fdb/paper/erdos128_matching_intersection.tex'
GEN={
 'audit/build/measure_env/archive-receipts.json':('audit/tools/measure_dependencies.py','save(WORK/"archive-receipts.json",receipts)'),
 'audit/build/catalogue-acceptance.json':('audit/tools/catalogue_acceptance.py','dump(RECEIPT, result)'),
 'audit/build/colored-kernel-tables.json':('audit/tools/colored_type_tables.py','if write:path.write_text(')}
def need(ok,why):
    if not ok: raise ValueError(why)
def git(*a):
    return subprocess.check_output(['git',*a])
def digest(b):
    return hashlib.sha256(b).hexdigest()
def read(n):
    return json.loads(Path(n).read_bytes())
def sha(n):
    return digest(Path(n).read_bytes())

def build():
    basic=read('PUBLICATION_MANIFEST.json')['files']
    registry=read('audit/lean_suite_manifest.json')
    origin=git('ls-tree','-rz','--name-only',BASE).decode().split('\0')
    allpaths=set(origin)
    byname=collections.defaultdict(list)
    for n in origin:
        byname[Path(n).name].append(n)
    links=[]
    for i,(src,t,proposed) in enumerate(read('maintenance/archive-links.json')):
        if proposed:continue
        need(t not in allpaths and sha(src)==basic[src]['sha256'],src)
        name=Path(t).name
        rec=dict(index=i,source=src,target=t,category='unrecoverable',replacement=None,
                 evidence='No authenticated destination in the base tree or identified producer.',
                 same_name_count=len(byname[name]))
        if t.endswith('.lean'):
            old=name=='R4_PhysicalCut.lean'
            dest=('proofs/historical/' if old else 'proofs/suite/')+name
            expected=registry['archived' if old else 'new'][name[:-5]]['source']
            need(sha(dest)==expected and all(sha(p)==expected for p in byname[name]),name)
            rec.update(replacement=dest,evidence='Module source SHA-256 from audit/lean_suite_manifest.json. All namesakes agree.')
        elif t=='audit/lean_suite/receipts/Rigidity_Fubini.json':
            dest='proofs/suite/receipts/'+name
            need(sha(dest)==registry['new']['Rigidity_Fubini']['receipt_sha256'],dest)
            rec.update(replacement=dest,evidence='Original receipt SHA-256 in audit/lean_suite_manifest.json, distinct from later clean build.')
        elif t=='current_release/arxiv_suite_v2/main_paper/en/anc/height-ledger.json':
            rec.update(replacement='main_paper/en/anc/height-ledger.json',evidence='Exact article-relative path and published inventory digest.')
        elif t.startswith(HYB+'ENTREGA_489/world_') and '/dependencies/' in t and name.startswith('paired_'):
            dest=HYB+t.split('/dependencies/')[1]
            need(sha(src)==sha(Path(dest).with_name('DENSITY_PROOFS.md')) and
                 all(sha(p)==sha(dest) for p in byname[name]),dest)
            rec.update(replacement=dest,evidence='Same relative link in byte-identical DENSITY_PROOFS.md. All archived copies of target agree.')
        elif t in GEN:
            producer,write=GEN[t]
            code=Path(producer).read_text('utf-8-sig')
            need(write in code and name in code,producer)
            rec.update(category='generated',producer=producer,
                       evidence='Historical writer identified. Its original inputs may be absent. No reconstruction claimed.')
        elif t==HYB+'sources/second/paper/erdos128_matching_intersection.tex':
            rec.update(category='external',url=EXT,sha256='5b964c2e1284ea63b428581c096cb5d427e66728479afcb55c84425d1b96cb82',
                       evidence='Upstream source at pinned revision checked separately. No proof of local byte identity.')
        elif name=='j-j_*':
            rec.update(evidence='Mathematical notation parsed as a link. No archival object inferred.')
        if rec['replacement']:
            dest=rec['replacement']
            need(dest in allpaths and sha(dest)==basic[dest]['sha256'],dest)
            rec.update(category='recoverable',sha256=sha(dest))
        links.append(rec)
    need(len(links)==207,'Unexpected number of pending citations')
    counts=collections.Counter(x['category'] for x in links)
    ledger=read(DIR+'frc6_verified.json')
    script=Path(DIR+'frc6_freeze.py').read_text('utf-8')
    need(PDF in script and PNG not in script and 'sha256={k:sha(P/k) for k in files}' in script,'freezer changed')
    missing=[]
    for name,h in ledger['sha256'].items():
        if not Path(DIR+name).is_file():missing.append(name)
        else:need(sha(DIR+name)==h,name)
    need(all(DIR+k not in allpaths for k in missing if k!=PDF),'unexpected base object')
    need(set(missing)=={PDF,'FractionalSix.olean','FractionalSixLift.olean'},missing)
    for n,h in ledger['external_inputs'].items():need(sha(HYB+n)==h,n)
    floors=read(DIR+'s4p_floor_sources.json')
    for row in floors['uniform']+floors['regions']:
        need(sha(HYB+row['path'])==row['sha'],row['path'])
    for n in (PDF,PNG):
        need(not Path(DIR+n).exists() and digest(git('show',BASE+':'+DIR+n))==basic[DIR+n]['sha256'],n)
    need(ledger['sha256'][PDF]==basic[DIR+PDF]['sha256'] and PNG not in ledger['sha256'],'BCL hash')
    return dict(base=BASE,counts=counts,links=links,bcl=dict(
        omitted={DIR+k:basic[DIR+k]['sha256'] for k in (PDF,PNG)},
        freezer=DIR+'frc6_freeze.py',missing_inputs=missing,
        preexisting_missing=[k for k in missing if k!=PDF]))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--write',action='store_true')
    a.add_argument('--restore',type=Path,help='New separate directory for the two historical objects only')
    args=a.parse_args()
    data=build()
    if args.write: INDEX.write_bytes((json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode())
    need(read(INDEX)==data,'stale pending-link ledger')
    if args.restore:
        out=args.restore.resolve()
        need(not out.is_relative_to(Path.cwd().resolve()),'choose a new path outside this repository')
        out.mkdir(exist_ok=False)
        for n,h in data['bcl']['omitted'].items():
            d=out/n
            d.parent.mkdir(exist_ok=True,parents=True)
            with d.open('xb') as f:f.write(git('show',BASE+':'+n))
            need(sha(d)==h,n)
        print('Two reference copies restored. No frozen Lean objects supplied.')
    print(data['counts'], 'Missing freezer inputs:',data['bcl']['missing_inputs'])
