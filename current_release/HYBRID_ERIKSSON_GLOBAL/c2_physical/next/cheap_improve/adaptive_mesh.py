from certify import *
def recurse(T,a,b,c,d,dep,m):
    r=box(T,a,b,c,d)
    if r is None:return (0,1,dep)
    if r.get("gap",-1)>0:
        m.append((a,b,c,d,r));return (1,0,dep)
    assert dep<40,(a,b,c,d)
    if b-a>F(1,1000)*(d-c):z=(a+b)/2;cells=[(a,z,c,d),(z,b,c,d)]
    else:z=(c+d)/2;cells=[(a,b,c,z),(a,b,z,d)]
    l,h=[recurse(T,*v,dep+1,m) for v in cells]
    return (l[0]+h[0],l[1]+h[1],max(l[2],h[2]))
if __name__=="__main__":
    m=[];T=F(2397,100000);a=recurse(T,F(39,100),F(41,100),F(0),F(1),0,m);print(a)
    out={"T":str(T),"initial_x":["39/100","41/100"],"initial_f":[0,1],"counts":a,"cells":[[str(v) for v in z[:4]]+[str(z[4]["C"]),str(z[4]["gap"])] for z in m]}
    (D/"adaptive_2397.json").write_text(json.dumps(out,indent=2),encoding="utf-8")

