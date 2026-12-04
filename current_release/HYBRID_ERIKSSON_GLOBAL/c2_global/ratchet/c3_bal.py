from c3 import *
import balanced_safe
from functools import lru_cache

def run_bal(tag,b,lo,hi):
    def rewrite(src):
        src=src.replace('yield from libboot.arms.bank(b,h/2)','yield from libboot.arms.bank(b,h/2)\n        yield from balanced_safe.bank(b,l,h)')
        src=src.replace('elif k.startswith("ARMS_"):yield libboot.arms.regenerate(k,b,h/2)','elif k.startswith("ARMS_"):yield libboot.arms.regenerate(k,b,h/2)\n                elif k.startswith("BAL_"):\n                    try:yield balanced_safe.row(k,b,l,h)\n                    except ValueError:pass')
        src=src.replace('for k,_,_ in libboot.arms.separate(p,b,65,seed):yield libboot.arms.regenerate(k,b,hi/2)','for k,_,_ in libboot.arms.separate(p,b,50,seed):yield libboot.arms.regenerate(k,b,hi/2)\n        yield from balanced_safe.separate(p,b,lo,hi,seed)')
        # Retarget the integer square direction to a valid physical pricing recipe with closest parameter tuple.
        addition="""    memo={}
    def closest(inds,nams,co):
        key=(tuple(inds),tuple(co))
        if key not in memo:
            v=np.array(list(map(float,map(F,co))))
            memo[key]=min(inds,key=lambda j:float(np.linalg.norm(v-np.array(list(map(float,map(F,nams[j][2])))))))
        return memo[key]
    code=code.replace('                    if sel:', '                    if not sel and keys[key]:sel=[closest(keys[key],nams,z["coeff"])]\\n                    if sel:')
"""
        src=src.replace('    scope=dict(engine.trial.__globals__,',''+addition+'    scope=dict(engine.trial.__globals__,closest=closest,')
        return src
    f=run;env=dict(f.__globals__,balanced_safe=balanced_safe)
    exec(compile(rewrite(inspect.getsource(f)),"global_with_balanced_arms","exec"),env)
    env["run"](tag,b,lo,hi)
if __name__=="__main__":run_bal(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

