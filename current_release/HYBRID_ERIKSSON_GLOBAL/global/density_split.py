from common import *
def density_tables():
    all0=graphs()
    lut={}
    for h,adj in enumerate(all0[6][1]):
        A=np.array(adj);per=np.array(list(itertools.permutations(range(6))));keys=sum(A[per[:,i],per[:,j]]<<k for k,(i,j) in enumerate(itertools.combinations(range(6),2)))
        lut.update({int(i):h for i in np.unique(keys)})
    total=np.zeros((38,410),dtype=int);edge=total.copy()
    for hid,adj in enumerate(all0[8][1]):
        for a,b in itertools.combinations(range(8),2):
            c=[i for i in range(8) if i not in (a,b)];h=lut[sum(adj[c[i]][c[j]]<<k for k,(i,j) in enumerate(itertools.combinations(range(6),2)))]
            total[h,hid]+=1;edge[h,hid]+=int(adj[a][b])
    assert np.all(total.sum(axis=0)==28)
    return total,edge
def make():
    tot,ed=density_tables();w=weights();n=sum(w);w=[v/n for v in w];p=tot.astype(object)@w;q=ed.astype(object)@w;rho=sum(q)/28
    r=[a/b if b else None for a,b in zip(q,p)]
    delta=sum(F(sum(map(sum,graphs()[6][1][i])),30)*v/28 for i,v in enumerate(q))-rho**2
    good=[i for i,v in enumerate(p) if v>F(1,10000)]
    low=min(good,key=lambda i:r[i]);high=max(good,key=lambda i:r[i]);mid=((r[low]+r[high])/2).limit_denominator(10000)
    assert r[low]<mid<r[high]
    print("density",float(rho),"defect",float(delta),"post range",float(r[low]),float(r[high]),low,high,"split",mid)
    out=dict(den=28,low_type=low,high_type=high,density=rho,delta=delta,split=mid,low_slack=(q[low]-mid*p[low])/28,high_slack=(mid*p[high]-q[high])/28,min_dstar=min(w),
             observations=[dict(type=i,p=v/28,joint=q[i]/28,posterior=r[i]) for i,v in enumerate(p)])
    write("density_split.json",out)
    return out
if __name__=="__main__":make()

