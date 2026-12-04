from disintegrate import witnesses
from catalog import *
def vector(terms,i):
    a=np.full(1031,F(0),dtype=object)
    for k,q in terms.items():
        m,d=primitives()[k];rr=m.getrow(i).tocoo()
        a[rr.col]+=np.array([q*int(x)/d for x in rr.data],dtype=object)
    return a
def metrics(a,p,d):
    v=sum(a*p)/d;spread=max(a)-min(a)
    if v>=0 or spread<=0:return None
    return dict(mean=v,minimum=min(a),maximum=max(a),radius=-v/(2*spread))
def run():
    irr=read(HERE.parent/"audit"/"bridge_rows.json");idx=np.array(read(HERE.parent/"audit"/"bridge_tables.json")["color_to_plain"]);res={}
    for name,w,b in witnesses():
        p,d=phi_for(w);pr=primitives();means=expected(p,d);possible=[]
        for tag,terms in catalog(b,"E").items():
            vals=values(terms,means);mt=sum(float(q)/pr[k][1]*pr[k][0] for k,q in terms.items())
            for i,v in enumerate(vals):
                if v>=0:continue
                arr=mt.getrow(i).toarray().ravel();sz=np.ptp(arr)
                if sz:possible.append((-float(v)/(2*sz),tag,i,terms))
        _,tag,i,terms=max(possible,key=lambda s:s[0]);r=metrics(vector(terms,i),p,d)
        assert r and r["radius"]>0
        row=dict(label=tag,type=i,terms=terms,**r);entry=irr[name];cert=entry["cert"]
        y=np.array(list(map(F,cert["y"])),dtype=object);z=metrics(y[idx],p,d);bb=list(map(F,entry["box_density"]));low,high=map(F,[cert["lo"],cert["hi"]]);rho=F(entry["p_density"])
        assert z and low<=rho<=high
        # The six-vertex uncolored density statistic ranges from 0 to 9/15.
        rr=z["radius"];span=F(3,5)
        if low>bb[0]:rr=min(rr,(rho-low)/span)
        if high<bb[1]:rr=min(rr,(high-rho)/span)
        assert rr>=0
        z["usable_radius"]=rr;z["density_interval"]=[low,high];rad=max(rr,row["radius"])
        res[name]=dict(colored=row,bridge=z,guaranteed_tv_radius=rad,branch="colored" if rad==row["radius"] else "bridge")
        print(name,float(rad),flush=True)
    save("neighborhoods.json",res)
if __name__=="__main__":run()
