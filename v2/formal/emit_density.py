#!/usr/bin/env python3
"""Check or emit integer inputs for the eight-position low-density proof.
Usage: python -I -S -B emit_density.py --anc PATH/TO/anc [--emit]
Default operation only reads. Pass the ancillary directory of the density paper.
"""
import argparse,sys,hashlib,json,re
from math import lcm,factorial
from itertools import permutations
from pathlib import Path
from collections import Counter
if not __debug__:raise SystemExit('assertions must be enabled')
sys.dont_write_bytecode=True
P=Path(__file__).parent/'src'/'data'/'density'
SCALE=10**6*factorial(8)
Z=10**20*factorial(8)
N=410

def zig(v):return v*2 if v>=0 else -2*v-1
def pack(xs,n):return b''.join(x.to_bytes(n,'little')for x in xs)
def big(m,w):return pack([zig(x)for t in m for x in t],w)
def digest(b):return hashlib.sha256(b).hexdigest()
def save(name,b,emit):
    p=P/(name+'.bin')
    if emit:p.write_bytes(b)
    else:assert p.read_bytes()==b,p.name
    return dict(name=name,bytes=len(b),sha256=digest(b))
def key(f,A):return f.code(A,range(len(A)))
def rootsym(f,A):
    return sum(f.code(A,j)==key(f,A)for j in permutations(range(len(A))))
def offset(c,r):return sum(len(c[k])for k in range(0,r,2))

def gram(f,cat,doc,r,j,emit):
    root=cat[r][j]
    k=(8-r)//2
    labels=1<<(k*r+k*(k-1)//2)
    tags=bytearray(labels)
    raw=f.basis(root,k)
    n=len(set(raw.values()))
    for t,col in raw.items():
        w=sum(z<<(r*i)for i,z in enumerate(t))
        tags[w]=col
    g=doc['fac']['factors'][offset(cat,r)+j]
    matrix=f.dot_matrix(g,n)
    # The source supplies rows of F. Lean takes dot products of columns.
    blob=pack([n,key(f,root),labels],2)+tags+big(matrix,16)+big(zip(*g),6)
    return dict(**save(f'g{r}_{j}',blob,emit),dim=n,key=key(f,root),
                labels=labels,positions=len(raw),products=n**3)

def tiles(r,masks):
    names=sorted(masks)
    first=[(e,i,j) for e in range(2) for j in names for i in names if i<=j and not(e and i&j)]
    tail=[(0,i,j)for j in names for i in names if i<=j] if r==4 else [(0,0,0)]
    def lane(v):
        keys=[e+2*(i+64*j)for e,i,j in v]
        lookup=[0]*(max(keys)+1)
        for t,x in enumerate(keys):lookup[x]=t
        return [len(keys),len(lookup)],pack(keys,2)+pack(lookup,2)
    lx,bx=lane(first)
    ly,by=lane(tail)
    events={}
    for e,i,j in first:
        for _,k,l in tail:
            pos=(e,masks[i],masks[j])
            if r==4:pos+=(masks[k],masks[l])
            assert pos not in events
            events[pos]=len(events)
    assert len(events)==len(first)*len(tail)
    return lx+ly,bx+by,events

def cell_rows(row,mask,r):
    n=len(row[1])
    q,p,v=[0]*n,[0]*n,[0]*n
    if len(row)>7:q=row[7]
    if len(row)>8:p,v=row[8:10]
    return [zig(c) for i in range(1<<r)
            for c in ((row[1][mask[i]],v[mask[i]],q[mask[i]],p[mask[i]])if i in mask else (0,0,0,0))]
def norm(vec):
    assert len(vec)==N
    n=max(map(abs,vec))
    assert n>0
    return n

def rounded(grids,multiplier,vec,den=None):
    if den is None:den=10**14*norm(vec)
    for d,grid in grids.items():
        factor=multiplier*10**d
        for i,z in enumerate(vec):
            grid[i]-=(-(factor*z))//den

def correspondence(f,cat):
    # Recover the host order directly from the Lean uncoloured book.
    s=(P.parents[1]/'HostData'/'EightBase.lean').read_text('utf8')
    data=int(re.search(r'def book8 : Book := ⟨410,0x([0-9a-f]+)⟩',s)[1],16)
    labels={key(f,A):i for i,A in enumerate(cat[8])}
    assert len(labels)==N
    pairs=[]
    for j in range(N):
        value=(data>>(72*j))%(1<<72)
        assert value<1<<64
        A=tuple(tuple(value>>(8*i+k)&1 for k in range(8))for i in range(8))
        assert A==tuple(zip(*A)) and all(A[i][i]==0 for i in range(8))
        code,perm=min((f.code(A,p),p) for p in f.representatives(A,-1))
        i=labels[code]
        assert all(A[perm[k]][perm[l]]==cat[8][i][k][l]for k in range(8)for l in range(8))
        pairs.append(i)
    assert sorted(pairs)==list(range(N))
    return pairs

def seal(f,cat,doc,r,j,emit,ext,mask,seq,guard,prices,precise,errors,grids):
    addr=doc['six_template_order']
    keyslot=addr[j] if r==6 else j
    root=cat[r][j]
    events=ext[keyslot]
    keys=mask[keyslot]
    assert keys=={u:i for i,u in enumerate(f.independent(root))}
    sizes,lanes,table=tiles(r,keys)
    assert set(events).issubset(set(table))
    values=[0]*len(table)
    meta=[]
    cells=[]
    def add(u,n,col):
        assert u>0 and n>0
        for y,index in col:
            value=-((-u*y)//n)
            assert u*y<=n*value<u*y+n
            values[index]+=value
    if r==6:
        aut=rootsym(f,root)
        for h in range(2):
            pos=2*keyslot+h
            u=SCALE*doc['fac']['weights'][pos]
            n=norm(guard[pos])*2*aut
            meta.extend([u,n])
            add(u,n,((25*m[0]-4 if h==0 else 7751-40000*m[0],k)for m,k in table.items()))
    else:meta.extend([0,1,0,1])
    picked=0
    for i,rate in enumerate(seq):
        row=doc['policies'][i]
        if (len(row)==7)!=(r==6) or row[0]!=keyslot:continue
        picked+=1
        assert row[2]==96
        u=SCALE*doc['fac']['weights'][76+i]
        v=f.purchase(row,rate,events)
        rounded(grids,doc['fac']['weights'][76+i],v)
        n=norm(v)
        D=lcm(*(x.denominator for x in rate))
        a,d=0,1
        if len(row)==11:
            y=f.rational(row[10]);a,d=y.numerator,y.denominator
        meta.extend([prices.index(rate),D,*(zig(int(x*D))for x in rate),zig(a),d,u,n])
        cells.extend(cell_rows(row,keys,r))
        add(u,n,f.coefficients(row,rate,table))
    for event,hits in events.items():
        for h,t in hits:
            precise[h]+=values[table[event]]*t
            errors[h]+=t*(picked+(2 if r==6 else 0))
    blob=pack([key(f,root),picked,1<<r,*sizes],2)+pack(meta,24)+pack(cells,4)+lanes+pack(map(zig,values),16)
    return dict(**save(f's{r}_{j}',blob,emit),key=key(f,root),root_order=keyslot,
                policies=picked,sizes=sizes,events=len(events),
                tested=len(values),products=picked*len(values))

def make(f,emit):
    doc,sig=f.decode('density7751.json.gz')
    assert sig=='4118a381811a7cce8998cbb812c7b59d4a25dda884f11e2ecdd374d3d3a20567'
    cat=f.catalogue()
    if emit:P.mkdir(parents=True,exist_ok=True)
    grams=[];packs=[]
    events={}
    aliases={}
    precise=[0]*N
    errors=[0]*N
    grids={18:[0]*N,30:[0]*N}
    for r in range(0,8,2):
        sums,ext,mask,shape=f.tables(cat,doc,r)
        if r==6:ext,mask=(f.reorder(x,doc['six_template_order'])for x in (ext,mask))
        events[r]=ext
        aliases[r]=mask
        for j,g in enumerate(sums):
            for i,z in enumerate(g):precise[i]+=z
            rounded(grids,1,g,Z)
            grams.append(gram(f,cat,doc,r,j,emit))
    direct=f.first_guard(cat)
    guard=tuple(f.guards(events[6],cat,doc['six_template_order'],direct))
    assert len(guard)==76
    for i,x in enumerate(guard):rounded(grids,doc['fac']['weights'][i],x)
    rows=doc['policies']
    seq=[f.descriptor(row,aliases[6 if len(row)==7 else 4])for row in rows]
    prices=sorted(set(seq))
    assert len(prices)==334
    for r in (4,6):
        for j in range(len(cat[r])):
            packs.append(seal(f,cat,doc,r,j,emit,events[r],aliases[r],seq,guard,prices,precise,errors,grids))
    assert len(grams)==48 and len(packs)==45
    assert sum(x['policies']for x in packs)==2289
    assert max(precise)<0 and len(doc['agg'])==N
    for h,z in enumerate(doc['agg']):
        # Comparison with the coarser independently verified host bounds.
        assert (z-2413)*100*factorial(8)<precise[h]<z*100*factorial(8)+errors[h]
    assert grids[18]==doc['agg']
    idx=correspondence(f,cat)
    k=precise.index(max(precise))
    assert k==402
    marks={str(d):{'totals':lst,'maximum':max(lst),
                   'hosts':[i for i,v in enumerate(lst) if v==max(lst)]}
           for d,lst in grids.items()}
    for v in marks.values():assert v['maximum']<0 and v['hosts']==[k]
    assert all(10**d*precise[i]<=grid[i]*Z+10**d*errors[i]
               for d,grid in grids.items()for i in range(N))
    return dict(source=sig,grams=grams,packs=packs,
        comparison=dict(grids=marks,lean_index=idx.index(k),paper_index=k,
                        lean_to_paper=idx,paper_code=key(f,cat[8][k])),
        totals=dict(dot_products=sum(x['dim']**2 for x in grams),
                    scalar_products=sum(x['products']for x in grams),
                    policies=sum(x['policies']for x in packs),
                    cells=sum(x['tested']for x in packs),
                    evaluations=sum(x['products']for x in packs),
                    bytes=sum(x['bytes']for x in grams+packs),
                    gross_max=max(precise),at=precise.index(max(precise)),
                    scale=Z,rounding_units_max=max(errors)),
        signed_sums=precise)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--anc',type=Path,required=True)
    parser.add_argument('--emit',action='store_true')
    cmd=parser.parse_args()
    sys.path.insert(0,str(cmd.anc.resolve(strict=True)))
    import check_density
    print(json.dumps(make(check_density,cmd.emit),sort_keys=True,indent=2))

if __name__=='__main__':main()
