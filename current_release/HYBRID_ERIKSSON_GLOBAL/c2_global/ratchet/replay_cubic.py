from replay_balanced import *
import cubic
def check_cube(tag,b,lo,hi):
    f=check
    base=f.__globals__["replay"]
    import linecache
    src=inspect.getsource(base)
    src=src.replace('        if k.startswith("ARMS_"):', '        if k.startswith("CUB_"):\n            j,x,d=cubic.regenerate_cub(k,b,lo/2,hi/2);assert j==k;fresh[k]=(x,d)\n        elif k.startswith("ARMS_"):')
    src=src.replace('sum(r["family"].startswith("ARMS_") for r in rows)','sum(r["family"].startswith(("BAL_","CUB_","ARMS_")) for r in rows)')
    src=src.replace('        elif k.startswith("ARMS_"):', '        elif k.startswith("BAL_"):\n            j,x,d=balanced_safe.row(k,b,lo,hi);assert j==k;fresh[k]=(x,d)\n        elif k.startswith("ARMS_"):')
    src=src.replace("F(3,125)<b","F(3,125)<=b")
    ns=dict(base.__globals__,cubic=cubic,balanced_safe=balanced_safe)
    exec(compile(src,"exact_common_and_asymmetric_cubic","exec"),ns);ns["replay"](tag,b,lo,hi)
if __name__=="__main__":check_cube(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]),F(sys.argv[4]))

