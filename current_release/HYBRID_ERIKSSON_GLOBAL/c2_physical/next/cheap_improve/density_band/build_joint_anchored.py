from pathlib import Path
p=Path(__file__).parent
def fresh(src,out,parts):
    s=(p/src).read_text(encoding="utf-8-sig")
    for a,b in parts:
        assert a in s,a
        s=s.replace(a,b)
    (p/out).write_text(s,encoding="utf-8")
fresh('joint_price.py','anchored_lp.py',[
 ('mpasible','mpasible')] if False else [
 ('def support(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,t,b,lam):','def support(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,t,b,lam,cs):'),
 ('if low==0:A-=lam','if low==1 and side==1:A=0;B=1-cs;C=-(1-cs)*t\n            if low==0:A-=lam'),
 ('    A=[];B=[]','    cs=Q(1,2)-lam/(x*k)\n    A=[];B=[]'),
 ('for W in [a*d,top-a*d]:','for W in [a*d,(1-cs) if not low else top-a*d]:'),
 ('top,t,b,ell)','top,t,b,ell,cs)')])
fresh('joint_rows.py','anchored_filters.py',[
 ('def exclude(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,t,b,lam):','def exclude(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,t,b,lam,csite):'),
 ('if low==0:A-=lam','if low==1 and side==1:A=0;B=1-csite;C=-(1-csite)*t\n            if low==0:A-=lam'),
 ('def wins(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D):','def wins(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,csite):'),
 ('    r=(r0+r1)/2','    from anchored_prices import bank\n    r=(r0+r1)/2'),
 ('t,b,l) for t,b,l in proposals(r))','t,b,l,csite) for t,b,l in bank)')])
fresh('joint_check.py','anchored_verify.py',[
 ('def rejects(K,U,S,R,q,Y,X,L,D,delta):','def rejects(K,U,S,R,q,Y,X,L,D,delta,csite):'),
 ('    for t,b,ell in filters((R.a+R.b)/2):','    from anchored_prices import bank\n    for t,b,ell in bank:'),
 ('return (z-t)*cov','if high and positive:cov=1-csite\n            return (z-t)*cov')])
fresh('discover_pricesweep.py','discover_anchored.py',[
 ('import gate_v10 as gate','import gate_v13 as gate'),('import joint_rows','import anchored_filters as joint_rows'),('from joint_price import price','from anchored_lp import price'),
 ("z['L'],z['D']))","z['L'],z['D'],z['c']))"),
 ('if any(joint_rows.exclude(*args,*[float(v) for v in c]) for c in cand):continue','if any(joint_rows.exclude(*args[:-1],*[float(v) for v in c],args[-1]) for c in cand):continue'),
 ('float(pt[3])>args[-1]','float(pt[3])>args[-2]'),('args[-1],row[2]','args[-2],row[2]'),
 ('"pricesweep_"','"anchored_"'),('len(fails)>=9','len(fails)>=3')])

