from pathlib import Path
src=(Path(__file__).parent/"control_sites_v9.py").read_text(encoding="utf-8-sig")
p="""    from joint_variance_first import reduce
    from joint_variance_second import charge as upper_charge
    from independent import iv
    opt1=reduce(K,mu,ss,r,r,t,t,dmax,a,u,L,dd,V+1)
    opt2=upper_charge(K,iv(mu),iv(ss),iv(r),iv(t),iv(y),iv(x),L,dd,V+1)
    assert V<=opt1 and opt1==opt2,(V,opt1,opt2)
"""
exec(compile(src.replace("    active=0",p+"    active=0").replace("site_physical_controls_v9.json","site_controls_variance_prices.json"),"variance_controls","exec"))

