"""Make the local source index from the immutable base plus reviewed editorial changes."""
from pathlib import Path
import hashlib, json, subprocess, sys
BASE='d26e5a482204e59e8509d5843cd43778425c6415'
INDEX='v2/MANIFEST.json'
def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def expected():
    raw=subprocess.check_output(['git','show',BASE+':'+INDEX])
    doc=json.loads(raw)
    doc['revision']='local-maintenance'
    doc['base_commit']=BASE
    doc['base_manifest_sha256']=hashlib.sha256(raw).hexdigest()
    changes={}
    for n,h in doc['sources'].items():
        if not (n.startswith('v2/documents/') or n in {
                'CITATION.cff','v2/articles.json','v2/ARTICLES.md','README.md','README.es.md',
                'THIRD_PARTY_NOTICES.md','RELATED_WORK.md','v2/heritage/INVENTORY.md'}):
            continue
        new=sha(n)
        if new!=h:
            changes[n]=h
            doc['sources'][n]=new
    doc['replaced_sha256']=changes
    return doc
if __name__=='__main__':
    data=expected()
    if sys.argv[1:]==['--write']:
        Path(INDEX).write_bytes((json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n').encode())
    elif sys.argv[1:] or data!=json.loads(Path(INDEX).read_bytes()):
        raise SystemExit('Mismatch against base version and editorial allowlist')
    print(len(data['replaced_sha256']),'editorial changes in base source set')
