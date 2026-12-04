"""Provide finite certificates for covering the real minimum-degree polytopes by half profiles.

Every nontrivial cut has exactly one negative generator. The twenty nonvertex
points left by this construction are each a mixture of two listed vertices.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
from census import OUT

ROOT=OUT/"main_paper/en/anc"

def numbers(values):
    return [str(x) for x in values]

def build():
    raw=(ROOT/"vega-degree.json").read_bytes()
    checked=runpy.run_path(str(ROOT/"check-degree-profiles.py"))
    rows=[]
    for d in json.loads(raw):
        matrix=d["adjacency"]
        n=len(matrix)
        vertices,guards,base=checked["enumerate_polytope"](matrix,d["omega"],d["k"])
        assert len(base)==len(set(base))==n
        archive=[tuple(Q(v,d["scale"]) for v in x) for x in d["vertices"]]
        assert set(archive)==vertices
        c=Q(13,38)
        slack=d["k"]-c*sum(d["omega"])
        assert slack>0
        K=[[d["omega"][i]*(matrix[i][j]-c)/slack for j in range(n)] for i in range(n)]
        assert all(sum(ks[j] for ks in K)==1 for j in range(n))
        assert all(sum(base[t][i]*K[t][j] for t in range(n))==int(i==j) for i in range(n) for j in range(n))
        stages=[]
        points=list(base)
        for g in guards:
            indices=[t for t,x in enumerate(points) if x[g]<0]
            assert len(indices)==1
            bad,=indices
            remaining=[j for j in range(len(points)) if j!=bad]
            s=-points[bad][g]
            clipped=[]
            for j in remaining:
                x,y=points[bad],points[j];h=y[g]
                assert h>0
                z=tuple((s*v+h*u)/(s+h) for u,v in zip(x,y))
                assert z[g]==0
                clipped.append(z)
            new=[points[i] for i in remaining]+clipped
            assert len(set(new))==len(new)
            stages.append(dict(guard=g,bad=bad,bad_depth=str(s),retained_indices=remaining,
                    input_count=len(points),output_count=len(new),given_heights=numbers(p[g] for p in points),
                    points=[numbers(p) for p in new]))
            points=new
        reductions=[]
        for z in points:
            if z in vertices:
                i=archive.index(z)
                reductions.append([i,i,"0"])
                continue
            for i,j in combinations(range(len(archive)),2):
                x,y=archive[i],archive[j]
                u=next(t for t in range(n) if x[t]!=y[t])
                q=(z[u]-x[u])/(y[u]-x[u])
                if 0<q<1 and all((1-q)*a+q*b==v for a,b,v in zip(x,y,z)):
                    reductions.append([i,j,str(q)])
                    break
            else:
                raise ValueError(f"No two-vertex expression for {z}")
        assert set(archive)<=set(points)
        rows.append(dict(labels=d["labels"],raw=[numbers(w) for w in base],
                  coefficients=[numbers(ks) for ks in K],slack=str(slack),
                  stages=stages,vertex_mixtures=reductions,final_count=len(points),
                  additional_points=sum(i!=j for i,j,q in reductions)))
    assert [r["additional_points"] for r in rows]==[0,0,10,10]
    return dict(data_sha256=sha256(raw).hexdigest(),
          barycentric_formula="theta_i = (Omega_i/slack)*(degree_i-c), sum theta=1, theta_j>=0. For a unit-mass w the expression for theta is also K w; raw^T K=I.",
          stages_formula="Retain each good generator of height h and add its zero-height contact with the unique bad generator of height -s. The contact is (s*good+h*bad)/(s+h).",
          vertex_mixture_formula="Each triple [i,j,t] reconstructs its output point as (1-t)W_i+tW_j in the order of the four physical tables.",rows=rows)

if __name__=="__main__":
    result=build()
    p=OUT/"build/catalogue-degree-hulls.json"
    p.write_text(json.dumps(result,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf-8",newline="\n")
    print([(r["final_count"],r["additional_points"]) for r in result["rows"]])
