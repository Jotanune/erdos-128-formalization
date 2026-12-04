from replay_c3 import *
import balanced_safe
def check(tag,b,lo,hi):
    f=replay;orig=inspect.getsource(f)
    src=orig.replace("F(3,125)<b","F(3,125)<=b")
    src=src.replace('        if k.startswith("ARMS_"):', '        if k.startswith("BAL_"):\n            j,x,d=balanced_safe.row(k,b,lo,hi);assert j==k;fresh[k]=(x,d)\n        elif k.startswith("ARMS_"):')
    src=src.replace('sum(r["family"].startswith("ARMS_") for r in rows)','sum(r["family"].startswith(("BAL_","ARMS_")) for r in rows)')
    ns=dict(f.__globals__,balanced_safe=balanced_safe);exec(compile(src,"exact_balanced_dual","exec"),ns);ns["replay"](tag,b,lo,hi)
if __name__=="__main__":check(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

