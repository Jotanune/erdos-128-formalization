"""Independent exact checks for the density argument.
Run python -I -S -B check_profiles.py [directory of the extracted certificate ZIP]
"""
import itertools, json, sys
from fractions import Fraction as Q
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
b=Q(23,1000);c0=Q(2,25);g=Q(4,27)
T=lambda c,v:2*b+4*b*v+c*v*v
def bern(f,lo,hi,positive=True):
    # Evaluate a polynomial of degree at most three at 0,1/3,2/3,1.
    z=lambda t:f(lo+(hi-lo)*t)
    a,d=z(Q(0)),z(Q(1))
    u,v=27*z(Q(1,3))-8*a-d,27*z(Q(2,3))-a-8*d
    b,c=(2*u-v)/18,(2*v-u)/18
    assert all(isinstance(j,Q)for j in (a,b,c,d))
    for t in (Q(1,4),Q(1,2),Q(3,4)):
        s=1-t
        assert z(t)==a*s**3+3*b*s*s*t+3*c*s*t*t+d*t**3
    if positive:assert min(a,b,c,d)>=0,(lo,hi,a,b,c,d)
    return list(map(str,[a,b,c,d]))
r=8*b
assert r*r/((1-r)**2+r/2)==Q(1058,23683)>Q(1,25)
assert all(2*(1+2*c0)*T(c0,u)-(1+u)*(4*b+2*c0*u)==4*c0*c0*(u-Q(241,320))**2+Q(799,4000000)for u in map(Q,range(3)))
tab=[(200,250,1120,24,5640),(250,300,1010,988,1840),(300,350,930,1172,1140),
     (350,400,900,1215,980),(400,600,878,1005,1475),(600,700,855,-114,3340),
     (700,1000,840,1477,1067)]
parts=[(Q(i,20),Q(i+1,20),4*b/(1-Q(i,20)))for i in range(4)]
full=[];partial=[];lighter=[]
for left,right,c,e,d in tab:
    x,y=Q(left,1000),Q(right,1000)
    c,e,d=Q(c,10000),Q(e,10000),Q(d,10000)
    assert parts[-1][1]==x
    L=lambda u:e+d*u
    M=lambda u:(1+u)/2
    assert all(0<L(u)<M(u)/2 for u in (x,y))
    partial.append(bern(lambda u:4*L(u)*T(c,u)-M(u)*(L(u)+4*b+c*u)**2,x,y))
    for lo,hi,j in parts+[(x,Q(1),c0)]:
        def F(u):
            v=max(lo,min(hi,(u-L(u)-4*b)/(1+2*j)))
            return M(u)*((u-v)**2/2-L(u)*(u-v)+T(j,v)-T(c,u))+2*L(u)*T(c,u)
        cut={x,y}
        for v in [lo,hi]:
            z=(v*(1+2*j)+e+4*b)/(1-d)
            if x<z<y:cut.add(z)
        if lo==Q(2,5)and x==Q(7,10):
            # A change of projection alone does not suffice in this one case.
            assert sorted(cut)==[x,Q(35497,44665),y]
            end=Q(35497,44665)
            original=bern(F,x,end,False)
            assert Q(original[2])==-Q(2699313157523,49874055625000000)
            midpoint=(x+end)/2
            right=bern(F,midpoint,end,False)
            assert min(map(Q,right))<0
            cut.update([midpoint,(midpoint+end)/2])
        for p,q in itertools.pairwise(sorted(cut)):
            full.append([*map(str,[x,y,lo,hi,p,q]),bern(F,p,q)])
    parts.append((x,y,c))
for lo,hi,j in parts:
    assert j>=Q(21,250)and j*(1+lo/7)>=4*b
    for p,q in itertools.pairwise(sorted({lo,hi,max(lo,min(hi,Q(1,2)))})):
        def L(j,u):
            return 4*b+(j-g)*u if q<=Q(1,2)else 2*b+j*u
        def D(u):return 1 if q<=Q(1,2)else 1+u
        lighter.append([bern(lambda u:L(j,u)-Q(59,1000)*D(u),p,q),
                        bern(lambda u:L(j,u)*(1+Q(11,10)*u)-4*b*D(u),p,q),
                        bern(lambda u:L(Q(21,250),u)-Q(117,2000)*D(u),p,q)])
assert 4*b+(c0-g)*Q(13,50)==Q(37,500)+Q(19,67500)
assert [2*b+(4*b-Q(59,200))*u+Q(37,500)*u*u for u in (Q(13,50),Q(1))]==[-Q(1111,625000),-Q(83,1000)]
assert (len(full),len(partial),len(lighter))==(75,7,12),(len(full),len(partial),len(lighter))
def trio(source):
    hosts=json.loads((source/'CODEX_NATIVE_RESEARCH/density/S43/replay.json').read_bytes())['catalogue']
    assert len(hosts)==410
    agg={}
    for j,w in enumerate(hosts):
        A=[[0]*8 for _ in range(8)]
        for i,(a,b) in enumerate(itertools.combinations(range(8),2)):
            A[a][b]=A[b][a]=(w>>i)&1
        val=0
        for six in itertools.combinations(range(8),6):
            if any(sum(A[i][k]for k in six)!=1 for i in six):continue
            x,y=set(range(8))-set(six)
            for s in itertools.permutations(six):
                if A[s[0]][s[5]] and A[s[1]][s[4]] and A[s[2]][s[3]] and all(tuple(i for i,t in enumerate(s)if A[t][z])in ((0,1),(2,4),(3,5)) for z in [x,y]):
                    val+=2*(1-2*A[x][y])
        if val:agg[j]=val
    assert agg=={40:12,106:24,262:-12}
    return agg
result={'unbisected':original,'right_first_bisection':right,'partial':partial,'full':full,'lighter':lighter,'trio':trio(Path(sys.argv[1]))if len(sys.argv)>1 else None}
print(json.dumps(result,indent=1,sort_keys=True))
