"""Write a navigable reading copy without changing any archived Markdown."""
from pathlib import Path
import json,re,sys,posixpath,html,os,subprocess
from urllib.parse import unquote,urlsplit,quote
out=Path(sys.argv[1]).resolve()
if out.is_relative_to(Path.cwd()):raise ValueError('Choose a new directory outside the checkout')
out.mkdir(parents=True,exist_ok=False)
subprocess.run([sys.executable,'-I','-S','-B','maintenance/history.py'],check=True)
classified=json.loads(Path('maintenance/pending-links.json').read_bytes())['links']
lookup={(r['source'],r['target']):r for r in classified}
rows=json.loads(Path('maintenance/archive-links.json').read_bytes())
index=['# Historical reading copies','','Missing links are labelled. Possible matches by basename require human checking.','']
for name in sorted(set(n for n,_,_ in rows)):
    source=Path(name)
    dest=out/(str(len(index))+'.md')
    targets={d:p for s,d,p in rows if s==name}
    def rewrite(m):
        u=urlsplit(html.unescape(m[2]))
        if u.scheme or u.netloc or not u.path:return m[0]
        n=posixpath.normpath(posixpath.join(posixpath.dirname(name),unquote(u.path)))
        label=m[1]
        if n in targets:
            if not targets[n]:
                row=lookup[name,n]
                if n.endswith('/j-j_*'):return m[0]
                if row['category']=='recoverable':n=row['replacement']
                elif row['category']=='external':return '['+label+' (upstream source)]('+row['url']+')'
                elif row['category']=='generated':
                    label+=' (generating script)'
                    n=row['producer']
                else:return label+' (unavailable in the archive)'
            else:
                if n.removeprefix('docs/v1.0.0/')!=targets[n]:label+=' (possible match)'
                n=targets[n]
        if not Path(n).exists():raise ValueError(n)
        path=quote(Path(os.path.relpath(Path(n).resolve(),out)).as_posix())
        return '['+label+']('+path+('#'+u.fragment if u.fragment else '')+')'
    text=re.sub(r'\[([^\]\n]*?)\]\(([^()\n]*(?:\([^()\n]*\)[^()\n]*)*)\)',rewrite,source.read_text('utf-8-sig'))
    dest.write_bytes(text.encode())
    index.append('* ['+name+']('+dest.name+')')
(out/'README.md').write_bytes(('\n'.join(index)+'\n').encode())
print(len(index)-4,'reading copies')
