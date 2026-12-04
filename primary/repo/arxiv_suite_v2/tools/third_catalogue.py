"""Replay the frozen twelve-vertex catalogue, its colourings and its support alternatives."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
from zipfile import ZipFile

SUITE = Path(__file__).resolve().parents[1]
PACKS = SUITE.parent / "Checkpoint1/01_INVENTARIO/copias"
# Member hashes are those of the original, versioned Checkpoint 1 inventory.
PINS = {
    "imports/meringer-12-4-4.asc": (38, "e74dbadd21cddf15bf28e7a2712adaa47cfc7d5ff7039c4f881d70ae7374f93d"),
    "boundary_kernel_colours_r15_result.json": (30, "f8bb2cbfeae7470f6eceb5478107626cba3ba365c828c3fd4e39e11caebcd013"),
    "counterexample-r13-h11-support-certificates.json": (34, "87a6f0d95841fbb27f06fe795e7ad5a7dee24e704f21dd6656489d0428c3357e"),
    "h11_support_orbits_r13_result.json": (38, "4b2200196950bf15591ca0def19218ce94aecf903ddad84df4af1329dbe5b037"),
}

def member(name):
    batch, expected = PINS[name]
    with ZipFile(PACKS / f"lote-{batch:04}.zip") as archive:
        raw = archive.read(name)
    if sha256(raw).hexdigest() != expected:
        raise ValueError(f"Incorrect frozen member {name}")
    return raw

def graphs():
    text = member("imports/meringer-12-4-4.asc").decode("ascii")
    result = {}
    for graph in re.split(r"(?m)^Graph ",text)[1:]:
        lines = graph.splitlines()
        n = int(lines[0].removesuffix(":"))
        adjacency = []
        for line in lines[1:]:
            if "Taillenweite:" in line:
                break
            if line.strip():
                v, targets = line.split(":")
                assert int(v)==len(adjacency)+1
                adjacency.append(sorted(int(k)-1 for k in targets.split()))
        assert len(adjacency)==12 and all(len(set(row))==4 for row in adjacency)
        for i,row in enumerate(adjacency):
            assert i not in row
            for j in row:
                assert i in adjacency[j] and set(row).isdisjoint(adjacency[j])
        patterns = [p for p in combinations(range(12),4) if all(j not in adjacency[i] for i,j in combinations(p,2))]
        result[n] = adjacency, patterns
    assert set(result)==set(range(1,13))
    return result

def replay():
    models = graphs()
    colours = json.loads(member("boundary_kernel_colours_r15_result.json"))["records"]
    three = {}
    for row in colours:
        if row["removed_pattern_indices"]:
            continue
        n = row["H"]
        pats = models[n][1]
        colour = [row["colours"][str(i)] for i in range(len(pats))]
        assert row["kernel_order"]==len(colour) and len(set(colour))==row["certified_colours"]
        for i,j in combinations(range(len(pats)),2):
            assert colour[i]!=colour[j] or not set(pats[i]).isdisjoint(pats[j])
        if max(colour)<3:
            three[n] = colour
    assert set(three)=={3,4,5,6,7,8,9,10,12}
    adjacency, pats = models[11]
    certs = json.loads(member("counterexample-r13-h11-support-certificates.json"))
    assert [list(p) for p in pats]==certs["patterns"]
    canonical = sorted(pats.index(tuple(row)) for row in adjacency)
    extras = sorted(set(range(20))-set(canonical))
    assert certs["canonical"]==canonical and certs["extras_bit_order"]==extras
    assert len(certs["records"])==256
    feasible, dual = [], []
    def support(mask):
        return sorted(canonical+[v for j,v in enumerate(extras) if mask & (1<<j)])
    for mask,row in enumerate(certs["records"]):
        keys = support(mask)
        assert row["mask"]==mask and row["support"]==keys
        primal = row["kind"]=="positive_primal"
        assert primal or row["kind"]=="strict_subregularizer"
        v = list(map(Fraction,row["weights" if primal else "lambda"]))
        assert len(v)==len(keys) and min(v)>=0 and sum(v)==1
        sums = [sum(x for j,x in zip(keys,v) if set(pats[i]).isdisjoint(pats[j])) for i in keys]
        if primal:
            assert min(v)>0 and min(sums)>=Fraction(1,3)
            feasible.append(mask)
        else:
            assert max(sums)<=Fraction(1,3) and min(sums)<Fraction(1,3)
            dual.append(mask)
    orbits=json.loads(member("h11_support_orbits_r13_result.json"))["orbits"]
    orbit_members=[]
    for group in orbits:
        source=group["representative"]
        for mask in group["masks"]:
            perm=group["pattern_maps_from_representative"][str(mask)]
            assert sorted(perm)==list(range(20))
            assert sorted(perm[v] for v in canonical)==canonical
            assert sorted(perm[v] for v in support(source))==support(mask)
            assert all(set(pats[i]).isdisjoint(pats[j])==set(pats[perm[i]]).isdisjoint(pats[perm[j]]) for i,j in combinations(range(20),2))
            orbit_members.append(mask)
    assert sorted(orbit_members)==feasible and len(dual)==233 and len(feasible)==23
    return dict(graphs=len(models),three_colourable=sorted(three),support_cases=256,feasible=len(feasible),excluded=len(dual),
                representatives=[g["representative"] for g in orbits],primaries={k:v[1] for k,v in PINS.items()})

def public_tables():
    models = graphs()
    colours = json.loads(member("boundary_kernel_colours_r15_result.json"))["records"]
    valid = {row["H"]:row for row in colours if not row["removed_pattern_indices"] and row["certified_colours"]<=3}
    supports = json.loads(member("counterexample-r13-h11-support-certificates.json"))
    orbits = json.loads(member("h11_support_orbits_r13_result.json"))
    return {
        "convention":"Catalogue entries are numbered 1 to 12. Vertices and independent four-sets are indexed from zero. The order of the four-sets is lexicographic.",
        "graphs":[{"entry":k,"neighbours":adj,"independent_four_sets":pats,
                   "colours":([valid[k]["colours"][str(i)] for i in range(len(pats))] if k in valid else None)}
                  for k,(adj,pats) in models.items()],
        "chvatal":{"neighbourhood_indices":supports["canonical"],"additional_indices":supports["extras_bit_order"],
                   "supports":supports["records"],"orbits":orbits["orbits"]}}

if __name__=="__main__":
    result=replay()
    appendix=json.dumps(public_tables(),ensure_ascii=False,separators=(",",":"))+"\n"
    for language in ("en","es"):
        directory=SUITE/"companions/companion_02_rigidity"/language/"anc"
        directory.mkdir(exist_ok=True)
        (directory/"occurrence-tables.json").write_text(appendix,encoding="utf-8",newline="\n")
    (SUITE/"build/third-catalogue.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(result["three_colourable"],result["feasible"],result["excluded"],result["representatives"])
