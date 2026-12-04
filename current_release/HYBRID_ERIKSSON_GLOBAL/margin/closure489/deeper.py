from regional_floor import *
import inspect
def flexible_function(fn,ns,replace):
    src=inspect.getsource(fn)
    for a,b in replace:assert a in src;src=src.replace(a,b)
    exec(src,ns);return ns[fn.__name__]
def general(t):
    direct=readers[1];alpha=direct.alpha_cap(t)
    b05.FLOOR=F(1,25)
    b07.ALPHA=b08.ALPHA=b09.ALPHA=alpha
    assert b05.psi(alpha)<t and b05.THIRD<alpha<b05.JOIN
    def compact(t):
        local={**b07.__dict__}
        fn=flexible_function(b07.compact_cell,local,[('assert 0 < linear_gap and 0 < convex_gap','assert 0 < convex_gap')])
        target=F(439,1000);ends=[b07.LEFT+(target-b07.LEFT)*k/256 for k in range(257)]
        rows=[fn(t,b07.Interval(a,b)) for a,b in zip(ends,ends[1:])]
        z=1-2*target;dev=12*t-6*(b07.P-b07.I)+12*b07.P*z;cg=t-b07.cubic_value(target,b07.I,b07.P,F(1,3))
        assert dev<0 and cg>0 and t>b07.I/2
        return dict(n=len(rows),join=target,convex_gap=min(q['convex_gap_in_normalized_J'] for q in rows),derivative=dev,cubic_gap=cg)
    dd=flexible_function(density,dict(globals()),[('psi==F(152779,6250000)<t','psi<t')])
    bud=flexible_function(budget,dict(globals()),[('F(152779,6250000)<t','b05.psi(b09.ALPHA)<t')])
    d={}
    for name,fn in [('B05',lambda:b05.cover(t,leaves,readers)),('B05_ends',lambda:b05.exterior_gaps(t)),('B07',lambda:compact(t)),('B08',lambda:dd(t)),('B09',lambda:bud(t))]:
        try:
            d[name]=fn()
            if name=='B05':assert not d[name]['open'] and sum(d[name]['counts'].values())==189
        except AssertionError as e:
            tb=e.__traceback__
            while tb.tb_next:tb=tb.tb_next
            d[name]=dict(error=tb.tb_frame.f_code.co_name,line=tb.tb_lineno,detail=d.get(name))
        print(t,alpha,name,(d[name].get('error','PASS') if isinstance(d[name],dict) else 'PASS'),flush=True)
    file=h/('weak_'+str(t.numerator)+'_'+str(t.denominator)+'.json')
    file.write_text(json.dumps(d,default=str,indent=2))
if __name__=='__main__':
    for s in sys.argv[1:]:general(F(s))

