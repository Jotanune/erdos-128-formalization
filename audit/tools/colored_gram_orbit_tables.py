"""Transcribe the three flag maps and all 63 packed Gram offsets from the original atlas."""
from colored_exact_contraction import BASE,OUT,read,sha
from colored_square_audit import lookup
from math import factorial
NS="SparseHalfSuite.ColoredCuts.FlagEncoder"

def csv(values):return ",".join(str(int(v)) for v in values)

def data():
    manifest=read(OUT/"manifest.json");atlas=manifest["atlas"]["0"]["names"]
    factors=[0]*manifest["atlas"]["0"]["coordinates"];start=0
    s=["import Main_ColoredGramOrbitCheck",f"namespace {NS}"]
    for k in (0,2,4):
        roots,flags,widths=lookup(k);factor=factorial((6-k)//2)**2;offsets=[]
        for i,n in enumerate(widths):
            off,size,d=atlas["gram"+str(start+i)];assert size==n*(n+1)//2 and d*factor==720
            offsets.append(off)
            assert all(v==0 for v in factors[off:off+size])
            factors[off:off+size]=[factor]*size
        ds=[csv(v) for v in (roots,flags,widths,offsets)]
        s+=[f"def shape{k} : Shape := (readShape "+" ".join('"'+v+'"' for v in ds)+f" {factor}).getD default"]
        start+=len(widths)
    assert start==63
    s += [f'def gramAtlas : GramAtlas := ⟨shape0,shape2,shape4,(IntegerLedger.parseInts "{csv(factors)}").getD #[]⟩',
          "theorem flag_dimensions : (gramAtlas.factors.size,shape0.widths.size,shape2.widths.size,shape4.widths.size)=(23715,1,6,56) := by native_decide",
          f"end {NS}",f"#print axioms {NS}.flag_dimensions"]
    return "\n".join(s)+"\n"

def chunk(start,n):
    s=["import Main_ColoredGramOrbitData",f"namespace {NS}",f"theorem orbit_{start:04} : gramAtlas.block {start} {n}=true := by native_decide",
       f"end {NS}",f"#print axioms {NS}.orbit_{start:04}"]
    return "\n".join(s)+"\n"

def write(name,s):
    p=BASE/"lean_suite"/(name+".lean")
    if not p.exists() or p.read_bytes()!=s.encode():p.write_bytes(s.encode())
    print(name,len(s))

if __name__=="__main__":
    import sys
    write("Main_ColoredGramOrbitData",data())
    if len(sys.argv)>1:
        low,n=map(int,sys.argv[1:]);assert 0<=low and n>0 and low+n<=1031
        write(f"Main_ColoredGramOrbit{low:04}",chunk(low,n))
