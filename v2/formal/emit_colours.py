"""Convert the article's finite three-colour witness to compact literal tables.

Input is the public article supplement, unchanged. No optimization, no
floating arithmetic, no call into a generator of the underlying certificate.
All literal matrices and final inequalities are checked in Lean.
"""
from pathlib import Path
from argparse import ArgumentParser
import gzip
import json
import hashlib
import struct
from collections import defaultdict

parser = ArgumentParser()
parser.add_argument("certificate", type=Path, help="density4859.json.gz from the supplementary files")
args = parser.parse_args()
raw = args.certificate.read_bytes()
if hashlib.sha256(raw).hexdigest() != '69798ebd6f99016a9bea3df3ee62c8cd5341e4e6268847150650eb3b78ccd973':
    raise ValueError("Unexpected input witness")
witness = json.loads(gzip.decompress(raw))
for name, val in {'claim':'4859/20000','guard':'2433/10000','trade':'2321/5000',
                  'lower':'32441/100000','upper':'8537/25000','lambda':'1/2','unit':10**24}.items():
    if witness[name] != val:
        raise ValueError(name)
base = Path(__file__).resolve().parent / 'src'
dest = base / 'data/colours'
dest.mkdir(exist_ok=True, parents=True)

def word(n, width=12):
    if type(n) is not int or n < 0:
        raise ValueError(n)
    return n.to_bytes(width,'little')

def signed(n, width):
    return word(2*n if n >= 0 else -2*n-1, width)

def columns(matrix):
    return list(zip(*matrix, strict=True))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def install(path, data):
    if path.exists() and path.read_bytes() == data:
        return
    path.write_bytes(data)

blocks = defaultdict(list)
lines = ["import Colours.Reader", "",
         "/-! Gram entries, signed columns and nonnegative scalar coefficients. -/",
         "namespace L128.Colours.Data",
         "open L128.Balance.Gram (MatrixBlock Booklet catalogue)", ""]
dimensions=[]
for i, m in enumerate(witness['squares']):
    key = m['mode'].lower()+str(m['q'] if m['mask'] is None else m['mask'])
    rows = m['factors']
    flags = m['codes']
    if (len(rows) != len(flags) or len(set(flags)) != len(flags)
            or any(len(row) != len(flags) for row in rows)):
        raise ValueError(key)
    # Index zero is a genuine zero column. All missing flags map to it.
    n = len(flags)+1
    ids = {x:j+1 for j,x in enumerate(flags)}
    tags = bytes(ids.get(k,0) for k in range(max(flags)+1))
    padded = [(0,)*n]+[(0,)+col for col in columns(rows)]
    b = struct.pack("<HHH", n, m['prefix'], len(tags)) + tags
    b += b''.join(signed(dot(x,y),12) for x in padded for y in padded)
    b += b''.join(signed(a,6) for x in padded for a in x)
    fname = f"block{i:02}.bin"
    install(dest/fname,b)
    lines.append(f'def block{i} : MatrixBlock := colourBlockData% "data/colours/{fname}"')
    blocks[key].append(f"block{i}")
    dimensions.append(n-1)
lines.append("")
bookkeys = ('g0','g2','g4','s1','t1','s3','t3','n0','n1','n2','n3')
if set(blocks)!=set(bookkeys):
    raise ValueError(set(blocks))
for key in bookkeys:
    q = 2 if key[0]=='n' else int(key[1])
    limit = 3**q * 2**(q*(q-1)//2)
    lines.append(f'def {key} : Booklet := catalogue {limit} [{",".join(blocks[key])}]')
lines.append("")

def toward(line):
    # Seven unsigned masks and their opposites. The signed selector
    # r_i is shifted into [0,total]. Its common shift has mean zero.
    total=sum(line)
    values=[sum((line[2*j+1]-line[2*j]) for j,mask in enumerate((1,2,4,8,3,5,6))
                if mask >> i & 1) for i in range(4)]
    delta=max(0,-min(values))
    out=[x+delta for x in values]
    if not all(0<=x<=total for x in out):
        raise ValueError('signed selector')
    return [total,delta]+out

for name, family in sorted({**witness["rows"],**witness["select"]}.items()):
    rs={int(k):row for k,row in family.items()}
    keys=sorted(rs)
    if name=='toward':
        rs={k:toward(row[14:])+toward(row[:14]) for k,row in rs.items()}
    if name in witness["select"] and not all(max(row[1:])<=row[0] for row in rs.values()):
        raise ValueError(name)
    width=len(rs[keys[0]])
    if any(len(row)!=width for row in rs.values()):
        raise ValueError(name)
    b=struct.pack("<HHI",width,len(keys),max(keys)+1)
    b+=b''.join(word(k,4) for k in keys)
    b+=bytes(12*width)+b''.join(word(x) for k in keys for x in rs[k])
    install(dest/(name+".bin"),b)
    lines.append(f'def row{name} : Sparse := colourTableData% "data/colours/{name}.bin"')

lines += ["", "def witness : Dossier :=",
    "  ⟨rowsize.atKey,rowpairs.atKey,rowdeg.atKey,rowR.atKey,rowslope.atKey,",
    "   (fun k=>combine rowsideG rowwindowG k 0),(fun k=>band rowSZG k 0),",
    "   combine rowsideV rowwindowV,band rowSZV,",
    "   (fun k=>(rowtoward.twist k 0,rowtoward.twist k 6)),",
    "   rowE.fixed,rowJ.fixed,rowV.fixed,",
    "   g0,g2,g4,s1,t1,s3,t3,n0,n1,n2,n3⟩", "", "end L128.Colours.Data", ""]
install(base/'Colours/Files.lean','\n'.join(lines).encode('utf-8'))
print(json.dumps(dict(blocks=len(dimensions),factors=sum(dimensions),
    entries=sum(n*n for n in dimensions),
    products_padded=sum((n+1)**3 for n in dimensions))))
