"""Read the public certificates and the byte literals used by Lean independently.
This check is for provenance. Lean proves the validity of the literals separately.
No local modules are imported. Inputs are never executed.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import argparse, gzip, hashlib, json, zipfile, re

HERE = Path(__file__).resolve().parents[1]
FAMILIES = ('objective','guard','link','gram','price')
SHA = 'da1a87343366cb4d408a7a4573dd40cf4346132ce63f4768db75cff23d51a259'
BOUNDS = ['23/125','2617/10000','59/200','157107/500000','15763/50000','3197/10000','1/2']
NAMES = ['Lower','West','Central','UpperA','UpperB','Tail']
MULTIPLIERS = [-1,0,0,1,1,0]
SCALE = 10**30
def need(test, message):
    if not test:
        raise ValueError(message)
def sha(f):
    with f.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()
def pairs(kv):
    o=dict(kv)
    need(len(kv)==len(o),'duplicate key')
    return o
def read(b):
    return json.loads(b,object_pairs_hook=pairs)

class Stream:
    def __init__(self,p):
        self.b=memoryview(p.read_bytes())
        self.pos=0
    def take(self,n):
        end=self.pos+n
        need(end<=len(self.b),'premature end')
        chunk=self.b[self.pos:end]
        self.pos=end
        return chunk
    def number(self):
        n=int.from_bytes(self.take(2),'little')
        chunk=self.take(n)
        need(n==0 or chunk[-1]!=0,'noncanonical natural number')
        return int.from_bytes(chunk,'little')
    def term(self,n):
        group,ident,neg,num,den=(self.number() for _ in range(5))
        need(group<5 and neg<2 and num>0 and den>0,'bad header')
        sgn=1-2*neg
        length=int.from_bytes(self.take(2),'little')
        need((n-1)*52<length<=n*52,'size of packed row')
        chunk=self.take(length)
        need(chunk[-1]!=0,'noncanonical row')
        v=[]; rounded=[]
        for i in range(0,n*52,52):
            v.append(sgn*(2**247-int.from_bytes(chunk[i:i+31],'little')))
            rounded.append(int.from_bytes(chunk[i+31:i+52],'little')-2**114)
        return FAMILIES[group],ident,sgn*num,den,v,rounded

def run(formal,exact):
    proof=formal/'src'/'Bound23'
    source=exact/'erdos128-23-1000-certificates.zip'
    need(sha(source)==SHA,'unrecognised certificate version')
    panels=read((formal/'panels.json').read_bytes())['panels']
    book=read((formal/'ledgers.json').read_bytes())['rows']
    need(len(book)==len(panels)==6,'programs')
    doc=[]; grand=Counter(); products=0
    with zipfile.ZipFile(source) as z:
        need(len(z.namelist())==len(set(z.namelist())),'duplicate archive name')
        for k,(letter,slab,ledger) in enumerate(zip('ABCDEF',panels,book,strict=True)):
            name=NAMES[k]; mult=MULTIPLIERS[k]
            need(name==slab['name']==ledger['program'] and mult==slab['multiplier'],name)
            cut=BOUNDS[k:k+2]
            need(cut==slab['exclude'],name)
            a,b=map(Fraction,cut)
            lo,hi=map(Fraction,slab['support'])
            need(lo<=a<b<=hi,name)
            shift=SCALE*min(mult*a,mult*b)
            need(shift.denominator==1 and shift==slab['shift'],name)
            raw=z.read('CODEX_NATIVE_RESEARCH/density/'+slab['file'])
            need(hashlib.sha256(raw).hexdigest()==slab['sha256'],name)
            U=read(raw)
            if k==5:
                U=U['regions'][0]['upper']
            lean=proof/(name+'.lean')
            need(sha(lean)==slab['source'],name)
            literals=re.findall(r'def row(\d+) : Line := ⟨0x([0-9a-f]+),(\d+),(\d+)⟩',lean.read_text(encoding='utf-8'))
            need(len(U)==len(literals)==(3 if k<2 else 2),name)
            margins=[]
            for j,(row,(ix,bits,margin,witness)) in enumerate(zip(U,literals,strict=True)):
                word=int(bits,16)
                need(int(ix)==j and word.bit_length()<=410*128 and len(row)==410,name)
                decoded=[(word>>(128*i))%(2**128)-2**127+int(shift) for i in range(410)]
                need(row==decoded and max(row)==row[int(witness)]==shift-int(margin) and int(margin)>0,name)
                margins.append(int(margin))
            n=len(U)*410
            packages=exact/'supplement'/'terms'/(letter+'.jsonl.gz')
            need(sha(packages)==ledger['source'],name)
            totals=[0]*n
            counter=Counter(); seen=0
            with gzip.open(packages,'rb') as rows:
                for batch in ledger['batches']:
                    ref=batch['module']
                    need(ref==letter+f'{seen:04}',ref)
                    path=formal/'src'/'data'/'terms'/(ref+'.bin')
                    need(sha(path)==batch['sha256'] and path.stat().st_size==batch['size'],ref)
                    need(sha(proof/'Terms'/(ref+'.lean'))==batch['lean'],ref)
                    stream=Stream(path)
                    need((stream.number(),stream.number())==(23003,batch['rows']),ref)
                    for _ in range(batch['rows']):
                        entry=read(next(rows))
                        kind,i,t,d,v,rounded=stream.term(n)
                        need((kind,i,t,d,v)==tuple(entry[key] for key in ('kind','id','num','den','v')), (ref,seen))
                        for j,h in enumerate(rounded):
                            need((h-1)*d < SCALE*t*v[j] <= h*d, (name,seen,j,'ceiling'))
                            totals[j]+=h
                        counter[kind]+=1
                        seen+=1
                    need(stream.pos==len(stream.b),ref)
                need(not rows.read(1),name)
            need(counter==Counter(ledger['breakdown']) and seen==ledger['count'] and n==ledger['cells'],name)
            need(totals==sum(U,[]),(name,'summed ceilings'))
            doc.append(dict(panel=name,density=cut,support=slab['support'],summands=seen,
                       by_family=dict(counter),cells=n,integer_margins=margins,entries=seen*n))
            print(name,seen,n,min(margins),flush=True)
            grand+=counter
            products+=n*seen
    need(grand==Counter(objective=3,guard=1078,link=304,gram=672,price=10951),'family census')
    return dict(certificate=SHA,denominator=SCALE,programs=doc,
                checked_cell_contributions=products,by_family=dict(grand),
                distinct_summed_cells=sum(r['cells'] for r in doc),
                smallest_integer_margin=min(min(r['integer_margins']) for r in doc))
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--formal',type=Path,default=HERE/'formal')
    a.add_argument('--exact',type=Path,default=HERE/'review'/'public')
    a.add_argument('--save',type=Path)
    opt=a.parse_args()
    result=run(opt.formal,opt.exact)
    if opt.save:
        opt.save.write_bytes((json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
    else:
        need(result==read((HERE/'crosswalk.json').read_bytes()),'receipt changed')
    print('Matched all', result['checked_cell_contributions'], 'contributions')
