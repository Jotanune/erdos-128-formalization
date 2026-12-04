from disintegrate import witnesses
from catalog import tables,phi_for
from common import *

def replay():
    models=read(HERE/"neighborhoods.json");bridge=read(HERE.parent/"audit"/"bridge_rows.json")
    maps=read(HERE.parent/"audit"/"bridge_tables.json");owners=maps["color_to_plain"];assert len(owners)==1031
    mon,upt,_,_=tables();radii={};wins=Counter()
    for name,w,b in witnesses():
        p,d=phi_for(w);r=models[name];co=r["colored"];tag=co["label"];j=co["type"]
        raw=tag.split("_")
        if raw[0]=="UPT":
            de,ka,la=map(F,raw[1:]);M=F(3197,10000)-8*T;t=M/(M+2*(F(1,2)-de)*T*la)
            A,B,C=t*la/2,1-t,t/(2*la)
            c=[-2*T-4*T*A,-4*T*B,-2*T-4*T*C,F(1,2)+de,F(1,2)-de,ka,-ka+C/2,-de+B/2,A/2]
            vec=sum(q*upt[j,i,:].astype(object) for i,q in enumerate(c))/F(720)
        elif raw[0]=="bern":
            t,pp,qq=map(int,raw[1:]);l,u=b[0];vec=np.zeros(1031,dtype=object)
            for x in range(pp+1):
                for y in range(qq+1):
                    a,den,_=mon[t,x+y]
                    v=F(math.comb(pp,x)*math.comb(qq,y)*(-1)**y,den)*(-l)**(pp-x)*u**(qq-y);vec+=v*a.getrow(j).toarray().ravel().astype(object)
        else:raise ValueError(tag)
        mean=sum(x*int(n) for x,n in zip(vec,p))/d;mn,mx=min(vec),max(vec)
        assert mean==F(co["mean"])<0 and mn==F(co["minimum"]) and mx==F(co["maximum"])
        c_rad=-mean/(2*(mx-mn));assert c_rad==F(co["radius"])
        cert=bridge[name]["cert"];y=list(map(F,cert["y"]));ex=sum(int(v)*y[own] for v,own in zip(p,owners))/d
        widths=F(3,5);extrema=[m.bit_count() for m in maps["graph6_masks"]];assert min(extrema)==0 and F(max(extrema),15)==widths
        radius=-ex/(2*(max(y)-min(y)));lb,ub=map(F,[cert["lo"],cert["hi"]]);l0,u0=map(F,bridge[name]["box_density"]);rho=F(bridge[name]["p_density"])
        if lb>l0:radius=min(radius,(rho-lb)/widths)
        if ub<u0:radius=min(radius,(ub-rho)/widths)
        assert radius==F(r["bridge"]["usable_radius"]) and ex<0
        z=max(radius,c_rad);assert z==F(r["guaranteed_tv_radius"])>0
        radii[name]=z;wins[r["branch"]]+=1
    stats=dict(files=len(radii),minimum=min(radii.values()),maximum=max(radii.values()),origin43=radii["round3_jointlaw_cuts_43_small.json"],winners=dict(wins),input_sha256=sha(HERE/"neighborhoods.json"))
    save("tv_receipt.json",stats);print(stats)
if __name__=="__main__":replay()
