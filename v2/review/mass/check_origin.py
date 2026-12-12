"""Optional provenance audit for the integer squares in Appendix B.

python -I -S -B check_origin.py <fixed_mass>/en/anc/partition-squares.json <anc_all.tar.gz>

The second argument is the archive linked by Balogh, Clemen and Lidicky
in their proof of Lemma 5.2, https://lidicky.name/pub/10problems/anc_all.tar.gz
Read only its two hashed plaintext arrays, never execute anything in it.
No input from this historical archive is needed by the article's proof.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib, json, math, sys, tarfile
if not __debug__:raise RuntimeError('Assertions required')
def sha(b):return hashlib.sha256(b).hexdigest()
raw=Path(sys.argv[1]).read_bytes()
blocks=json.loads(raw)
source=Path(sys.argv[2])
archive=sha(source.read_bytes())
assert archive=='acfe0d1b33f36e5b173a74eef6208f5ed77fb99c698b73be2f0b9dd2b4cc6e22'
file='anc_all/SDP_n7_LB_F_edges2__objective_lemma_5.2.txt.dat-s'
with tarfile.open(source,mode='r:gz') as f:
    data=f.extractfile(file).read()
    result=f.extractfile(file+'.result').read()
constraints=data.decode('ascii').splitlines()
order=list(map(int,constraints[2].split()[:18]))
assert len(blocks)==len(order)==18
def rows(lines):return (s.split()for s in lines if s.strip())
X={}
for which,b,i,j,value in rows(result.decode('ascii').splitlines()[1:]):
    if which!='2':continue
    ix=(int(b),int(i),int(j))
    assert ix not in X
    X[ix]=Q(value)
def square_round(a,d): # nearest integer to a/sqrt(d); no ties
    assert d>0
    q=math.isqrt(a*a//d)
    e=4*a*a-(2*q+1)**2*d
    assert e!=0
    return (q+(e>0))*(-1 if a<0 else 1)

lengths=[]
pivots=0
for b,(n,s) in enumerate(zip(order,blocks,strict=True),1):
    r=s['r']
    assert r==(5 if b<=14 else 3 if b<=17 else 1)
    target=6//math.factorial((7-r)//2)
    B=[[X[b,min(i,j)+1,max(i,j)+1]+Q(i==j,10**10)for j in range(n)]for i in range(n)]
    D=math.lcm(*(x.denominator for row in B for x in row))
    A=[[int(D*y)for y in row]for row in B]
    # Fraction-free Schur elimination. At step j, divide A by D*prev
    # to recover the remaining Schur complement of B. Thus the jth
    # triangular column has entries A[i,j]/sqrt(D*prev*A[j,j]).
    F=[[0]*n for _ in range(n)]
    prev=1
    for j in range(n):
        diag=A[j][j]
        assert diag>0
        pivots+=1
        for i in range(j,n):
            F[i][j]=target*square_round(10**7*A[i][j],D*prev*diag)
        for i in range(j+1,n):
            for k in range(i,n):
                q,m=divmod(diag*A[i][k]-A[i][j]*A[j][k],prev)
                assert m==0
                A[i][k]=A[k][i]=q
        prev=diag
    # The binary reader uses a new order of the flag indices.
    assert sorted(F)==sorted(s['F'])
    lengths.append(n)
which=((21,14),(21,71),(21,112),(20,3),(20,4))
U=[X[b,i,i]for b,i in which]
U[-1]+=X[21,120,120]
coeffs=[round(10**6*x)for x in U]
assert coeffs==[5448623422,550535257,6027862,1452168419,16726823478]
H={(20,4):[Q(0)]*107,(21,120):[Q(0)]*107}
for l,b,i,j,x in rows(constraints[4:]):
    key=int(b),int(i)
    if int(l)>0 and key in H:
        assert j==i
        H[key][int(l)-1]+=Q(x)
delta=max(abs(x-y)for x,y in zip(*H.values()))
assert delta==0
print(json.dumps(dict(archive_sha256=archive,solution_sha256=sha(result),input_sha256=sha(data),
   squares_sha256=sha(raw),orders=lengths,positive_pivots=pivots,matrix_entries=sum(n*n for n in lengths),
   numerators=coeffs,diagonal_padding='1/10000000000',unit=10**7,
   absolute_difference_of_archived_duplicate=str(delta)),sort_keys=True,indent=2))

