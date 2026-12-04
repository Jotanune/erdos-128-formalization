from pathlib import Path
here=Path(__file__).parent
def create(src,out,changes):
    t=(here/src).read_text(encoding="utf-8-sig")
    for a,b in changes:
        assert a in t,a
        t=t.replace(a,b)
    (here/out).write_text(t,encoding="utf-8")
fst="""    for shift in (F(1,8),F(1,4),F(1,3),F(1,2),F(2,3),F(3,4),F(1)):
        spectral=max(shift**2,4*(1-shift)**3/27)
        limit=(1-shift) if ht<=1-shift else 1+shift
        price=m2*(limit*m2+upper_root(limit**2*m2**2+4*spectral))/2
        corner=shift-1+ht
        root_price=corner*XYlo/(4*rh) if corner<=0 else corner*XYhi/(4*rl)
        cap=max(0,kc+root_price)*dd+XYhi*max(0,1+shift*av+price-S)/4
        up=min(up,cap)
"""
snd="""    for t in (Q(1,8),Q(1,4),Q(1,3),Q(1,2),Q(2,3),Q(3,4),Q(1)):
        radius=max(t*t,4*(1-t)**3/27)
        size=(1-t if (1-t)**2>=hcap else 1+t)
        price=z*(size*z+sqrtup(size*size*z*z+4*radius))/2
        bpar=t-1+hroot
        bscale=iv(bpar)*XY/r/4
        upper=min(upper,max(0,coeff+bscale.b)*D+XY.b*max(0,1+t*a+price-S)/4)
"""
create('gate_v10.py','gate_v11.py',[('    if flo<=up',fst+'    if flo<=up')])
create('check_v10.py','check_v11.py',[('    if i0<=upper',snd+'    if i0<=upper')])
create('verify_v10.py','verify_v11.py',[('gate_v10','gate_v11'),('check_v10','check_v11'),('verify_v10','verify_v11'),('v10_bound','v11_bound')])
create('scan_v10.py','scan_v11.py',[('gate_v10','gate_v11')])

