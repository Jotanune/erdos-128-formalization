"""Check both public listings and local copies of all 24 assets, without credentials."""
from pathlib import Path
import hashlib, json, sys, urllib.request
def get(url):
    with urllib.request.urlopen(url,timeout=60) as f:
        return f.read()
def require(value,topic):
    if not value:raise ValueError(topic)
def main(directory):
    z=json.loads(get('https://zenodo.org/api/records/25121164'))
    g=json.loads(get('https://api.github.com/repos/Jotanune/erdos-128-formalization/releases/tags/v2.0.0'))
    md=z['metadata']
    require(z['doi']=='10.5281/zenodo.25121164' and z['conceptdoi']=='10.5281/zenodo.24823077' and
            md['publication_date']=='2026-12-12' and md['version']=='2.0.0' and md['resource_type']['type']=='dataset'
            and md['access_right']=='open' and [a['name'] for a in md['creators']]==['Núñez Gallego-Albertos, Javier']
            and g['tag_name']=='v2.0.0' and not g['draft'],'record metadata')
    a={x['key']:x['checksum'] for x in z['files']}
    b={x['name']:x['digest'] for x in g['assets']}
    sums=get('https://zenodo.org/records/25121164/files/SHA256SUMS?download=1')
    require(sums==get('https://github.com/Jotanune/erdos-128-formalization/releases/download/v2.0.0/SHA256SUMS'),'channels')
    c={n:h for h,n in (s.split() for s in sums.decode().splitlines())}
    c['SHA256SUMS']=hashlib.sha256(sums).hexdigest()
    require(c['SHA256SUMS']=='4a4e2fea54a5c2f2a2f5d15644094ad40099a70a34774347e16d580056a61f5e','digest')
    require(len(c)==24 and a.keys()==b.keys()==c.keys(),'inventory')
    for n in a:
        f=directory/n
        with f.open('rb') as s:require('md5:'+hashlib.file_digest(s,'md5').hexdigest()==a[n],n)
        with f.open('rb') as s:require('sha256:'+hashlib.file_digest(s,'sha256').hexdigest()==b[n]=='sha256:'+c[n],n)
    print(len(c),'local release assets matched')
if __name__=='__main__':main(Path(sys.argv[1]))
