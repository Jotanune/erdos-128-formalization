from pathlib import Path
p=Path(__file__).parent
txt=(p/"control_sites.py").read_text(encoding="utf-8-sig")
code="""    from certify import upper_root
    M={v:2*W[v]-1 for v in Y}
    tau=lambda f:q(lambda v:d[v]*f(v))/r
    H=tau(lambda v:M[v]**2)
    second=1+4*(u-1)*L-4*u*a*r+4*a*a*(r*r+V)
    assert q(lambda v:M[v]**2)<=second
    assert H<=second+upper_root(V)/(2*r)
    m_b=lambda b:q(lambda v:2*G[b][v]-1)
    theta=lambda b:tau(lambda v:(2*G[b][v]-1)*M[v])
    B=p(lambda b:m_b(b)*(1-theta(b)))
    z=upper_root(V)/r
    bound=z*(z+upper_root(z*z+Q(16,27)))/2-(1-upper_root(H))*dd/r
    assert B<=bound
    charge=max(Q(0),1-a*r)**2/(4*a)+a*upper_root(V)/2
    assert all(weights[v]==0 or g[v]<=charge for v in Y), (x,r,charge,g,weights)
    assert E<=r*dd+upper_root(V*charge*dd)
"""
assert "    active=0" in txt
(p/"control_sites_v9.py").write_text(txt.replace("    active=0",code+"    active=0").replace('"site_physical_controls.json"','"site_physical_controls_v9.json"'),encoding="utf-8")

