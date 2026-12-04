"""Transcribe ordinary six-site primitive fields and their archived divisors."""
from colored_exact_contraction import read,OUT
from colored_feature_records import constructor
from colored_gram_orbit_tables import NS,write,csv
from colored_mark_orbit_tables import lean

def data():
    manifest=read(OUT/"manifest.json");side=manifest["atlas"]["0"];fs=[0]*side["coordinates"];rows=[]
    fs[0]=720
    extra=("C5Y","C5cover","edgeXoverlap","sharedX","xC5Y","xx","xy","yy")
    for nm,(offset,n,div) in sorted(side["names"].items(),key=lambda z:z[1][0]):
        if not nm.startswith("main"):continue
        assert n==1 and 36000000000%div==0
        fs[offset]=36000000000//div;nm=nm[4:]
        if nm in extra:desc=".auxiliary "+str(extra.index(nm))
        elif nm in ("yWW","ydW"):desc=".wedge "+lean(nm=="ydW")
        else:
            group,desc=constructor(nm,"large");assert group=="plain"
            if desc[0] in ("floor","crossing","window","swap"):desc=["root",("floor","crossing","window","swap").index(desc[0]),*desc[1:]]
            desc="."+desc[0]+(" "+" ".join(map(lean,desc[1:])) if len(desc)>1 else "")
        rows.append(f"({offset},{desc})")
    assert len(rows)==57
    s=["import Main_ColoredOrdinaryFields",f"namespace {NS}",
       "def ordinaryAtlas : OrdinaryAtlas := ⟨["+",".join(rows)+f'],(IntegerLedger.parseInts "{csv(fs)}").getD #[]⟩',
       "theorem ordinary_dimensions : (ordinaryAtlas.rows.length,ordinaryAtlas.factors.size)=(57,23715) := by native_decide",
       f"end {NS}",f"#print axioms {NS}.ordinary_dimensions"]
    return "\n".join(s)+"\n"

def chunk(start,n):
    return "\n".join(["import Main_ColoredPrimaryOrbit",f"namespace {NS}",
         f"theorem ordinary_{start:04} : primaryBlock {start} {n}=true := by native_decide",f"end {NS}",
         f"#print axioms {NS}.ordinary_{start:04}"])+"\n"

if __name__=="__main__":
    import sys
    write("Main_ColoredOrdinaryData",data())
    if len(sys.argv)>1:
        low,n=map(int,sys.argv[1:]);assert 0<=low and n>0 and low+n<=1031
        write(f"Main_ColoredOrdinaryOrbit{low:04}",chunk(low,n))
