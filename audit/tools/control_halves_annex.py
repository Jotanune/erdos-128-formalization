"""Emit and check the public list of optimal or enclosing physical halves on 70 controls."""
import csv
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from census import OUT, SP, read, sha

ANNEX="physical-halves.json"
def half_table():
    graphs={g["name"]:g for g in read(SP/"bank.json")}
    graphs["C5plusK2"]=dict(units=[8]*5+[5,5],edges=[[0,1],[1,2],[2,3],[3,4],[4,0],[5,6]])
    graphs["star10_winner"]=read(SP/"search.json")["winners"]["clip"]["row"]
    small={v["name"]:v for v in read(OUT/"build/control-extrema-fields.json")}
    intervals=read(OUT/"build/control-intervals-rational.json")["controls"]
    sphere=read(OUT/"build/spherical-exact-examples.json")["graphs"]["Higman_Sims"]
    fibres=read(SP/"r2_benchmarks.json")["Wagner100"]["groups"]
    with (OUT/"main_paper/en/anc/controls.csv").open(encoding="utf-8-sig",newline="") as fp:
        rows=list(csv.DictReader(fp))
    assert len(rows)==len(graphs)==70 and len(small)==60 and len(intervals)==8
    out=[]
    for row in rows:
        name=row["name"]
        g=graphs[name];u=g["units"];N=sum(u)
        if name in small:
            s=small[name]
            assert u==s["units"] and s["n"]==N
            f=[F(x,2*N) for x in s["occupation"]]
        elif name=="Wagner100":
            f=[F(0)]*len(u)
            for x,group in zip(small["Wagner_blowup"]["occupation"],fibres,strict=True):
                for i in group:
                    fill=min(x,2*u[i]);f[i]=F(fill,2*N);x-=fill
                assert x==0
        elif name=="Higman_Sims":
            mask=int(sphere["sign_mask"])
            f=[F(v,N) if mask>>i&1 else F(0) for i,v in enumerate(u)]
        else:
            f=list(map(F,intervals[name]["half"]))
        assert len(f)==len(u)==int(row["n"]) and all(0<=x<=F(v,N) for x,v in zip(f,u)) and sum(f)==F(1,2)
        assert all(i!=j for i,j in g["edges"]) and len({tuple(sorted(e)) for e in g["edges"]})==len(g["edges"])
        energy=sum((f[i]*f[j] for i,j in g["edges"]),F())
        assert energy==F(row["high"]),(name,energy,row["high"])
        assert (name in intervals)==(not bool(row["exact"]))
        masks=[0]*len(u)
        for i,j in g["edges"]:
            masks[i]|=1<<j;masks[j]|=1<<i
        # The public graph names match the other public tables. Hexadecimal row masks
        # have their least significant bit at vertex zero.
        out.append(dict(graph=name,integer_weights=u,edge_row_masks_hex=[hex(x) for x in masks],
            half=list(map(str,f)),energy=str(energy),lower=str(F(row["low"])),
            status="enclosure" if name in intervals else "exact"))
    return dict(convention="Edges are counted once. Vertex labels start at zero. Divide each integer weight by their sum. Half coordinates are the actual occupied masses. Edge row masks use bit j for vertex j.",
                controls=out)

def checked(write=False):
    data=half_table()
    serialized=(json.dumps(data,ensure_ascii=True,separators=(",",":"))+"\n").encode()
    for lang in ("en","es"):
        dest=OUT/"main_paper"/lang/"anc"/ANNEX
        if write and (not dest.exists() or dest.read_bytes()!=serialized):
            dest.write_bytes(serialized)
        assert dest.read_bytes()==serialized
    return {"controls":len(data["controls"]),"exact":sum(r["status"]=="exact" for r in data["controls"]),
            "intervals":sum(r["status"]=="enclosure" for r in data["controls"]),
            "sha256":sha(OUT/"main_paper/en/anc"/ANNEX)}
if __name__=="__main__":
    print(checked("--write" in sys.argv))
