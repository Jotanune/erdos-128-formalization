from bridge_lp import *
def widen():
    data=read(here/'bridge_separators.json');out={}
    for name,r in data.items():
        w=files[name];lo,hi=map(F,w['density']);p=list(map(F,w['p6']));rstar=F(w['density_at_p'])
        mode=next(k for k in ('extension','density','archival','component','point_component') if 'cert' in r.get(k,{}))
        s=r[mode]['cert'];y=list(map(F,s['y']));betas=[(tuple(k),F(v)) for k,v in s['multipliers']]
        if mode!='point_component':
            sure=(lo,hi);cert=s
        else:
            penalty=[F(0)]*38
            for (kind,k),b in betas:
                if kind in ('l','u'):penalty[k]+=b
            if max(penalty):
                delta=-F(s['expected'])/(2*max(penalty))
                sure=(max(lo,rstar-delta),min(hi,rstar+delta))
            else:sure=(lo,hi)
            shift,ny,score=exact_mix(*sure,p,y,betas)
            assert score<0
            cert=dict(y=ny,multipliers=betas,repair=shift,expected=score,lo=sure[0],hi=sure[1])
        out[name]=dict(mode=mode,box_density=[lo,hi],p_density=rstar,cert=cert)
    put('bridge_rows.json',out)
    print('full-box conditions',sum(v['mode']!='point_component' for v in out.values()),'positive-width',sum(F(v['cert']['hi'])>F(v['cert']['lo']) for v in out.values()),'worst margin',float(max(F(x['cert']['expected']) for x in out.values())))
if __name__=='__main__':widen()

