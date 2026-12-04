"""Authenticate the selective GitHub distribution; this is not fresh Lean elaboration."""
import argparse, collections, hashlib, importlib.util, json, pathlib, re, sys, tarfile
ROOT=pathlib.Path(__file__).resolve().parents[1]
def sha(path):
 with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def require(ok,message):
 if not ok:raise ValueError(message)
def read(path):return json.loads(path.read_bytes())
def verify(support=False):
 p=read(ROOT/'PUBLICATION_MANIFEST.json');m=read(ROOT/'SCIENTIFIC_MANIFEST.json')
 require(sha(ROOT/'SCIENTIFIC_MANIFEST.json')==p['scientific_manifest_sha256'],'Scientific inventory changed')
 require(m['lean']=='4.21.0' and m['mathlib']=='308445d7985027f538e281e18df29ca16ede2ba3','Environment revisions changed')
 selected={r:v for r,v in p['files'].items() if support or v['distribution']=='git'}
 for rel,rec in selected.items():
  f=ROOT/rel;require(f.is_file() and not f.is_symlink() and f.stat().st_size==rec['bytes'] and sha(f)==rec['sha256'],'File changed or missing: '+rel)
  if rec.get('original_scientific_source',False):
   require(m['files'][rel]['sha256']==rec['sha256'] and m['files'][rel]['bytes']==rec['bytes'],'Frozen scientific source changed: '+rel)
 lm=read(ROOT/'audit/lean_suite_manifest.json')
 require(lm['complete_mathematical_coverage'] is True and lm['coverage_obligations']=={},'Incomplete recorded mathematical coverage')
 require(len(lm['new'])==2443 and len(lm['archived'])==94 and len(m['modules'])==2537,'Research module population')
 declarations=sum(len(v['declarations']) for v in lm['new'].values())
 require(declarations==7329,'New declaration count')
 printed_axioms=collections.Counter();sources=0
 for name,cfg in m['modules'].items():
  require(cfg['source'] in selected and cfg['receipt'] in selected,'Missing research source or receipt')
  note=read(ROOT/cfg['receipt']);require(note['module']==name and note['source']==m['files'][cfg['source']]['sha256'] and note['olean']==m['files'][cfg['object']]['sha256'],'Original compilation identity: '+name)
  require('4.21.0' in note['version'] and 0<note['seconds']<=60,'Compiler receipt: '+name)
  for _,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",note['output']):
   for ax in axioms.split(','):
    if ax.strip():printed_axioms[ax.strip()]+=1
  code=(ROOT/cfg['source']).read_text(encoding='utf-8')
  # Reject unfinished-proof tokens in source outside Lean comments/strings.
  plain=re.sub(r'/\-.*?\-/|--[^\n]*|"(?:[^"\\]|\\.)*"','',code,flags=re.S)
  require(not re.search(r'\b(?:sorry|admit|axiom)\b',plain),'Forbidden unfinished proof or new axiom: '+name)
  cold=read(ROOT/m['clean_reconstruction']['proofs'][name])
  require(cold['olean']==note['olean'] and cold['output'].strip()==note['output'].strip() and cold['threads']==1 and 0<cold['seconds']<=60,'Independent compilation receipt: '+name)
  sources+=1
 require(set(printed_axioms)<= {'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'},'Unexpected axiom')
 closures=lm['six_site_physical_closure']
 require((closures['cases'],closures['active_multipliers'],closures['covered_original_leaves'],closures['residual_origins'],closures['residual_leaves_outside_result'])==(17,76196,867,16,3208),'Coloured physical assembly scope')
 require(m['strict_verification']['returncode']==0 and m['clean_reconstruction']['complete'] is True,'Original strict acceptance evidence')
 require(all(rel in selected for rel in m['regional_replays']['inputs'].values()),'Missing original regional-auditor input')
 require(len(m['editions'])==8 and len(m['english_archives'])==4,'Document population')
 for rel in m['english_archives']:
  with tarfile.open(ROOT/rel,'r:gz') as archive:
   names=[x.name for x in archive if x.isfile()]
  require(any(x.endswith('.bbl') for x in names) and not any(x.endswith('.bib') for x in names),'Submission bibliography: '+rel)
 spec=importlib.util.spec_from_file_location('portable',ROOT/'tools/portable_lean_replay.py');portable=importlib.util.module_from_spec(spec);spec.loader.exec_module(portable)
 portable.check_control_annex()
 result={'result':'PASS','scope':'Selected-file integrity and archived scientific acceptance evidence; no new Lean elaboration in this command.','files_checked':len(selected),'research_modules':sources,'new_declarations':declarations,'with_support':support,'recorded_axiom_occurrences':dict(printed_axioms),'pdfs':8,'arxiv_archives':4}
 print(json.dumps(result,indent=2));return result
if __name__=='__main__':
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--with-support',action='store_true');parser.add_argument('--report',type=pathlib.Path)
 a=parser.parse_args();result=verify(a.with_support)
 if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
