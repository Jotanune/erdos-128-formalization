from pathlib import Path
p=Path(__file__).parent
def fresh(src,out,parts):
    s=(p/src).read_text(encoding="utf-8-sig")
    for a,b in parts:
        assert a in s,a
        s=s.replace(a,b)
    (p/out).write_text(s,encoding="utf-8")
fst="""        alpha0=yl/b
        hshort=(upper_root((rl-tsite)**2+V)-(rl-tsite))/2
        law=tsite*L+max((1-csite)*(rh-tsite),(1-csite)*(rl-tsite))
        law+=max(0,1-csite-alpha0*tsite)*hshort+alpha0*(V+max(0,tsite-rl)**2)
        if rl-dd>2*law:return None
"""
snd="""        ratlo=(Y/X).a
        lower=r.a-h
        neg=(sqrtup(lower**2+V)-lower)/2
        coef=max(0,1-rate.a)
        addition=max(0,coef-ratlo*h)*neg+ratlo*(V+max(0,h-r.a)**2)
        law=h*L+coef*(r.b-h)+addition
        if r.a-D>2*law:return None
"""
sg=fst.replace('yl/b','y/b').replace('+V)','+best)').replace('V+max','best+max').replace('return None','return "anchor_cut_site"')
ss=snd.replace('1-rate.a','1-c.a').replace('h*L','h*lmax').replace('return None','return "anchor_cut_site"')
fresh('gate_v13.py','gate_v14.py',[('        if dd<rl-2*tsite*L-2*(1-csite)*above:return None','        if dd<rl-2*tsite*L-2*(1-csite)*above:return None\n'+fst)])
fresh('check_v13.py','check_v14.py',[('        if r.a-D>2*h*L+max(0,1-rate.a)*st:return None','        if r.a-D>2*h*L+max(0,1-rate.a)*st:return None\n'+snd),('sign_verify_v13','sign_verify_v14')])
fresh('sign_budget_v13.py','sign_budget_v14.py',[('        if dd<rl-2*tsite*L-2*(1-csite)*above:return "anchor_site"','        if dd<rl-2*tsite*L-2*(1-csite)*above:return "anchor_site"\n'+sg)])
fresh('sign_verify_v13.py','sign_verify_v14.py',[('        if r.a-D>2*h*lmax+max(0,1-c.a)*st:return "anchor_site"','        if r.a-D>2*h*lmax+max(0,1-c.a)*st:return "anchor_site"\n'+ss)])
fresh('verify_v13.py','verify_v14.py',[('gate_v13','gate_v14'),('check_v13','check_v14'),('sign_verify_v13','sign_verify_v14'),('sign_budget_v13','sign_budget_v14'),('verify_v13','verify_v14'),('v13_bound','v14_bound')])
fresh('scan_v13.py','scan_v14.py',[('gate_v13','gate_v14')])

