from pathlib import Path
src=(Path(__file__).parent/"control_sites_v9.py").read_text(encoding="utf-8-sig")
p="""    xu=x*x*p(lambda b:p(lambda z:G[b][z]))/2; k=Q(1,2)-x
    ctrue=(T-xu)/(x*k)
    for v in Y:
        if weights[v]==0 or d[v]<t:continue
        aw=q(lambda z:G[v][z]*W[z])
        assert ctrue*d[v]<=aw<=d[v]*(1-W[v])
    ctrue=min(Q(1),ctrue)
    for h in (t,max(t,(t+r)/2),max(t,r),max(t,r-Q(1,100)),max(t,r+Q(1,100))):
        diff=r-h
        plus=q(lambda v:max(0,d[v]-h))
        ub=(upper_root(diff**2+V)+diff)/2
        assert plus<=ub
        assert q(lambda v:d[v]*W[v])<=h*L+(1-ctrue)*plus
        assert dd>=r-2*h*L-2*(1-ctrue)*ub
"""
exec(compile(src.replace("    active=0",p+"    active=0").replace("site_physical_controls_v9.json","site_anchored_controls.json"),"anchored_controls","exec"))

