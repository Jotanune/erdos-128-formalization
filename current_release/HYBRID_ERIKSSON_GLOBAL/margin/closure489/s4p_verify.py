import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_physics import *
from s4p_rows import keys,row,floor_at,factors
from time import monotonic
def independent_factors(l,h,I):
    pp=attrs();g2=vector(lambda e,ee,*r:e*ee);g1=vector(lambda e,*r:e)
    D2=vector(lambda e,ee,z,*r:z);D3=vector(lambda e,ee,z,u,*r:u)
    p4=vector(lambda e,ee,z,u,p,*r:p);c4=vector(lambda e,ee,z,u,p,c,*r:c)
    S=npf([F(z in (1,3,4)) for z in range(7)]);P2=npf([F(z==1) for z in range(7)])
    bill=vector(lambda e,ee,z,u,p,c,f,o,*rs: F(ee*(e==0)*int((f==0)==(o==0)),2))
    assert np.all(S-P2==12*bill) and np.all(g2-4*p4+2*c4==P2/3)
    g=s2=D2-D3-2*p4+c4-(g1-2*D2)/3+(1-g1)/36
    u0=(None,)
    opts=[]
    for u in map(F,['1/4','7/24','1/3','3/8']):
        v=vector(lambda e,ee,z,uz,*rest:uz-2*u*z+u*u*e)
        lam=72*(1-u)/(5-6*u);d=(18-lam)/2
        upper=S+d*P2/3+lam*g+(lam-12)*v
        # Independently solve the quadratic of the density by three exact host constraints.
        # Here empty, one edge and two disjoint edges have (rho,rho^2) = (0,0),(1/6,0),(1/3,1/3).
        a=upper[0];b=6*(upper[3]-a);c=3*(upper[1]-a-b/3)
        assert np.all(upper==a+b*g1+c*g2) and c<0
        y=max(l,min(h,-b/(2*c)));val=a+b*y+c*y*y
        opts.append((val,u,d,lam*g+(lam-12)*v))
    val,u,d,guard=min(opts,key=lambda x:(x[0],x[1]))
    ret={'S':S,'N':1-S,'L':S-12*I*(1-h),'LR':12*(bill-(1-g1)*I),'U':val-S,'UT':val-S-d*P2/3,'UR':guard}
    ret['lo']=g1-l;ret['hi']=h-g1;ret['box']=(l+h)*g1-g2-l*h
    for k,t in [('sql',l),('sqm',(l+h)/2),('sqh',h)]:ret[k]=g2-2*t*g1+t*t
    return ret
def refjoint():
    # Pattern classification by permutations of the 4-site representatives, complementary subsets anchored at zero.
    mats=fin();lut={}
    def pack(g,ss):return sum(g[i][j]<<k for k,(i,j) in enumerate(itertools.combinations(ss,2)))
    for i,adj in enumerate(mats):
        for p in permutations(range(4)):lut[pack(adj,p)]=i
    arr=np.zeros((410,7,7),dtype=np.int64)
    for k,mask in enumerate(get(H/'audit/bridge_tables.json')['graph8_masks']):
        g=matrix(mask,8)
        for t in itertools.combinations(range(1,8),3):
            s=(0,)+t;q=[j for j in range(8) if j not in s]
            i,j=lut[pack(g,s)],lut[pack(g,q)];arr[k,i,j]+=1;arr[k,j,i]+=1
    assert np.all(arr==joint());return arr.reshape(410,49).astype(object)
def control():
    sys.path.insert(0,str(H/'structural'));from verify_structural import named
    idx=degreeindex();out=[]
    for name,g in named().items():
        n=len(g)
        for w in ([1]*n,[1+(7*i+2)%5 for i in range(n)]):
            M=sum(w);q=np.array([F(0)]*7,dtype=object)
            for s in itertools.combinations_with_replacement(range(n),4):
                mult=24//math.prod(math.factorial(k) for k in Counter(s).values())
                q[idx[ds(g,s)]]+=F(mult*math.prod(w[i] for i in s),M**4)
            assert sum(q)==1
            es=[0]*(1<<n)
            for mask in range(1,len(es)):
                bit=mask&-mask;i=bit.bit_length()-1;past=mask^bit
                es[mask]=es[past]+w[i]*sum(w[j]*g[i][j] for j in range(n) if (past>>j)&1)
            I=F(min(es[x]+es[(1<<n)-1-x] for x in range(1<<n)),M*M);rho=F(2*es[-1],M*M);l=max(F(0),rho-F(1,50));h=min(F(1,2),rho+F(1,50));rows=independent_factors(l,h,I)
            vals={k:sum(q*v) for k,v in rows.items()};assert min(vals.values())>=0
            sl=min(vals[key.split('_')[1]]*vals[key.split('_')[2]] for key in keys())
            out.append(dict(graph=name,weights=w,density=rho,I=I,min_factor=min(vals.values()),min_product=sl))
    return out
def main():
    j=refjoint();prices=get(HERE/'s4p_prices.json');work=0;z={}
    for tag,rec in prices.items():
        l,h=map(F,rec['rho']);a=np.load(HERE/rec['file'])['primal'];p=[max(F(0),F.from_float(float(v))) for v in a];m=max(v.denominator for v in p);v=np.array([int(m*t) for t in p],dtype=object)
        for b,t in rec['targets'].items():
            b=F(b);I=F(t['I']);assert I==floor_at(b,l,h)
            rr=independent_factors(l,h,I);matches=[]
            for key in keys():
                a,c=key.split('_')[1:];pr=np.outer(rr[a],rr[c]).ravel()
                den=math.lcm(*(x.denominator for x in pr));nums=np.array([int(x*den) for x in pr],dtype=object)
                coeff=j@nums;_,u,nd=row(key,b,l,h,I)
                assert np.all(coeff*nd==u*den*70)
                paid=F(int(coeff@v),int(sum(v))*den*70)
                if paid<0:matches.append((paid,key))
                work+=410
            assert [[k,str(q)] for q,k in sorted(matches)]==t['negative']
            z[tag+':'+str(b)]=len(matches)
    emit('s4p_verified.json',dict(host_prices=work,rows=len(keys()),snapshots=len(prices),scope_matches=z,differences=0,physical=control()))
    print(work,len(keys()),len(prices))
if __name__=='__main__':main()

