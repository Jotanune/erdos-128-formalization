from pathlib import Path
p=Path(__file__).parent
def change(src,dst,mods):
    t=(p/src).read_text(encoding="utf-8-sig")
    for a,b in mods:
        assert a in t,a
        t=t.replace(a,b)
    (p/dst).write_text(t,encoding="utf-8")
fst="""    csite=min(1,c)
    for tsite in (qh,max(qh,(qh+rl)/2),max(qh,rl),max(qh,rl-F(1,100)),max(qh,rl+F(1,100))):
        diff=rh-tsite
        above=(diff+upper_root(diff*diff+V))/2
        if dd<rl-2*tsite*L-2*(1-csite)*above:return None
"""
snd="""    for h in (q.b,max(q.b,(q.b+r.a)/2),max(q.b,r.a),max(q.b,r.a-Q(1,100)),max(q.b,r.a+Q(1,100))):
        bar=r.b-h;st=bar+sqrtup(bar**2+V)
        if r.a-D>2*h*L+max(0,1-rate.a)*st:return None
"""
sf=fst.replace('qh','qt').replace('F(1,100)','Q(1,100)').replace('+V)','+best)').replace('return None','return "anchor_site"')
ss=snd.replace("1-rate.a","1-c.a").replace("2*h*L","2*h*lmax").replace("return None",'return "anchor_site"')
change('gate_v10.py','gate_v13.py',[('    if flo<=up',fst+'    if flo<=up')])
change('check_v10.py','check_v13.py',[('    if i0<=upper',snd+'    if i0<=upper'),('sign_verify_v9','sign_verify_v13')])
change('sign_budget_v9.py','sign_budget_v13.py',[('    if joint_rows.wins',sf+'    if joint_rows.wins')])
change('sign_verify_v9.py','sign_verify_v13.py',[('    if joint_check.rejects',ss+'    if joint_check.rejects')])
change('verify_v10.py','verify_v13.py',[('gate_v10','gate_v13'),('check_v10','check_v13'),('sign_verify_v9','sign_verify_v13'),('sign_budget_v9','sign_budget_v13'),('verify_v10','verify_v13'),('v10_bound','v13_bound')])
change('scan_v10.py','scan_v13.py',[('gate_v10','gate_v13')])

