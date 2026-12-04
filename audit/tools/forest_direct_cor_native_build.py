"""Compile the two original forest checker IR closures into one separately pinned library."""
import json,sys,subprocess
from pathlib import Path
from forest_direct_cor_native import OWN,SHARED,prepare
from forest_direct_cor_delivery import BASE,HUB,digest
import forest_native_run as official
from forest_native_run import lean_slot
from forest_native_build import REPO,MATHLIB,BAT,CACHE,LEAN,THREADS
PREFIX='SparseHalfSuite.Cuts.DirectPanels.Correlated.'
TARGETS=['finalTable','clipTable']
UNIT='DirectForestIR'
def wsl(args):
    with lean_slot():
        rel='/mnt/'+OWN.drive[0].lower()+OWN.as_posix()[2:]
        p=subprocess.run(['wsl','-d','Ubuntu-24.04','--cd',rel,'--exec','/usr/bin/env',
          *[k+'='+v for k,v in THREADS.items()],'/usr/bin/timeout','55',*args],
          timeout=60,check=True,capture_output=True,encoding='utf-8')
    return p.stdout

def create():
    spec=prepare()
    old=(SHARED/'NativeExtract.lean').read_text(encoding='utf-8')
    template=old.replace('Main_ForestPricedTable','Main_ForestDirectCorTreeDecode').replace('NativeArchiveIR',UNIT)
    key='  let target : Lean.Name := `SparseHalfSuite.Cuts.DirectPanels.DegreeTape.pricedTable'
    assert template.count(key)==1
    template=template.replace(key,'  let targets : List Lean.Name := ['+', '.join('`'+PREFIX+t for t in TARGETS)+']')
    start=template.index('    visit env target');end=template.index('  let (_, st)',start)
    template=template[:start]+'    for target in targets do\n'+''.join('  '+s for s in template[start:end].splitlines(keepends=True))+template[end:]
    src=OWN/'DirectExtract.lean';src.write_bytes(template.encode())
    official.OUT=OWN
    assert official.run('extract-direct',['--run',src.name],55)['returncode']==0
    sym='l_'+PREFIX.replace('.','_')
    names=['initialize_'+UNIT,*[v for t in TARGETS for v in (sym+t,sym+t+'___boxed')]]
    (OWN/'direct_exports.map').write_text('{ global: '+'; '.join(names)+'; local: *; };\n',encoding='utf-8')
    linker=['gcc','-O2','-DNDEBUG','-fPIC','-shared','-I../joint-native/include',UNIT+'.c','-L../joint-native','-lArchiveRat',
        '-L../../../nexus_bound/.toolchains/lean-4.21.0-linux/lib/lean','-Wl,--version-script=direct_exports.map',
        '-Wl,-z,defs','-lleanshared','-o','lib'+UNIT+'.so']
    wsl(linker)
    actual=[ln.split()[-1] for ln in wsl(['nm','-D','--defined-only','lib'+UNIT+'.so']).splitlines()]
    assert sorted(actual)==sorted(names),(actual,names)
    owner={}
    for line in (OWN/(UNIT+'.symbols')).read_text().splitlines():
        mod=line.split()[0]
        if mod in owner:continue
        rel=Path(*mod.split('.'))
        if mod.startswith('Main_Forest'):src=HUB/rel.with_suffix('.lean');obj=src.with_suffix('.olean')
        elif mod.startswith('Mathlib.'):src=MATHLIB/rel.with_suffix('.lean');obj=MATHLIB/'.lake/build/lib/lean'/rel.with_suffix('.olean')
        else:raise KeyError(mod)
        owner[mod]={'source':digest(src),'olean':digest(obj)}
    info={'official_extractor':digest(SHARED/'NativeExtract.lean'),'priced_manifest':digest(SHARED/'build-manifest.json'),'exports':actual,
      'targets':[PREFIX+t for t in TARGETS],'owner':owner,'compiler':digest(LEAN/'bin/lean'),'linker':linker,
      'files':{f:digest(OWN/f) for f in ['DirectExtract.lean',UNIT+'.c',UNIT+'.symbols','direct_exports.map','lib'+UNIT+'.so','extract-direct.log.json']}}
    (OWN/'direct-manifest.json').write_bytes((json.dumps(info,indent=2)+'\n').encode())
    print('checked',len(owner),'original source/object pairs; exact exports',actual)
def repeat_ir():
    info=json.loads((OWN/'direct-manifest.json').read_bytes())
    original=OWN/'DirectExtract.lean'
    src=original.read_text().replace('"DirectForestIR.c"','"DirectForestIR.audit.c"').replace('"DirectForestIR.symbols"','"DirectForestIR.audit.symbols"')
    assert src!=original.read_text()
    dest=OWN/'DirectExtractConfirm.lean';dest.write_bytes(src.encode())
    official.OUT=OWN
    out=official.run('confirm-direct-ir',['--run',dest.name],55)
    assert out['returncode']==0
    for ext in ['c','symbols']:
        assert digest(OWN/(UNIT+'.audit.'+ext))==info['files'][UNIT+'.'+ext]
    print('Independent re-emission matched the original C and symbol list')
if __name__=='__main__':
    repeat_ir() if sys.argv[1:]==['verify'] else create()
