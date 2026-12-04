from pathlib import Path
src=(Path(__file__).parent/"control_anchored_site.py").read_text(encoding="utf-8-sig")
before="assert dd>=r-2*h*L-2*(1-ctrue)*ub"
after="""assert dd>=r-2*h*L-2*(1-ctrue)*ub
        minus=q(lambda v:max(0,h-d[v]))
        n2=q(lambda v:max(0,h-d[v])**2)
        assert plus-minus==r-h and n2<=V+max(0,h-r)**2
        law=h*L+(1-ctrue)*(r-h)+max(0,1-ctrue-a*h)*minus+a*(V+max(0,h-r)**2)
        assert q(lambda v:d[v]*W[v])<=law"""
assert before in src
exec(compile(src.replace(before,after).replace("site_anchored_controls.json","site_anchored_two_sides.json"),"both_sides","exec"))

