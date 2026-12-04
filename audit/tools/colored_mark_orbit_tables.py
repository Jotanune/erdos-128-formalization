"""Associate the slots of the marked archive with their physical constructors."""
from colored_exact_contraction import OUT,read
from colored_feature_records import constructor
from colored_gram_orbit_tables import NS,write,csv

def lean(x):
    return str(x).lower() if isinstance(x,bool) else str(x)

def data():
    manifest=read(OUT/"manifest.json");side=manifest["atlas"]["1"];fs=[None]*side["coordinates"];rows=[]
    for name,(offset,n,div) in sorted(side["names"].items(),key=lambda z:z[1][0]):
        assert n==1 and 14400000%div==0
        fs[offset]=14400000//div
        if name=="1":continue
        label=name.removeprefix("aux")
        if label=="U_mass":kind="none"
        else:
            c=constructor(label,"small" if label.startswith("sat") else "large")
            assert c[0]=="marked";tag,*args=c[1]
            kind="some (."+tag+" "+" ".join(map(lean,args))+")"
        rows.append(f"({offset},{kind})")
    assert len(rows)==24 and None not in fs
    s=["import Main_ColoredMarkedOrbit",f"namespace {NS}",
       "def markedAtlas : MarkAtlas := ⟨["+",".join(rows)+f'],#[{csv(fs)}]⟩',
       "theorem marked_dimensions : markedAtlas.rows.length=24 ∧ markedAtlas.factors.size=25 := by decide +kernel",
       f"end {NS}",f"#print axioms {NS}.marked_dimensions"]
    return "\n".join(s)+"\n"

def chunk(start,n):
    return "\n".join(["import Main_ColoredMarkedOrbitData",f"namespace {NS}",
         f"theorem marked_{start:04} : markedAtlas.block {start} {n}=true := by native_decide",f"end {NS}",
         f"#print axioms {NS}.marked_{start:04}"])+"\n"

if __name__=="__main__":
    import sys
    write("Main_ColoredMarkedOrbitData",data())
    if len(sys.argv)>1:
        low,n=map(int,sys.argv[1:]);assert 0<=low and n>0 and low+n<=5927
        write(f"Main_ColoredMarkedOrbit{low:04}",chunk(low,n))
