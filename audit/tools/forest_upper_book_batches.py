"""Specialize the checked row lists to original upper-root event positions in bounded batches."""
from collections import defaultdict
from hashlib import sha256
import json,sys
from itertools import chain
from forest_joint_panels import BASE, PACKAGE
from forest_direct_tables import receipts as explicit
from forest_direct_packed import receipts as compact
from forest_subdivision_tables import batches as splits

def catalogs(family):
    if family=="Direct":
        for _,rows,(name,src,decl) in chain(explicit(3),compact(137)):
            ns=decl.rsplit(".",1)[0]
            term=(f"directRows {ns}.rows {decl}" if "Audit" in name else
                  f"directBook {ns}.table {len(rows)} {decl}")
            yield name,term,[(e,k) for k,g in enumerate(rows) for e in g["events"]]
    elif family=="Split":
        for rows,(name,decl,_) in splits():
            ns=decl.rsplit(".",1)[0]
            yield name,f"splitBook {ns}.data {len(rows)} {decl}",[(r[0],k) for k,r in enumerate(rows)]
    elif family=="Supplement":
        groups=json.loads((BASE/"build/forest-extra-pure.json").read_bytes())["groups"]
        yield "Main_ForestSupplementalBand","supplementBook",[(e,k) for k,g in enumerate(groups) for e in g["events"]]
    elif family=="Early":
        from forest_joint_tables import records
        from forest_joint_packed import batches
        base=json.loads((BASE/"build/forest-priority-baseline.json").read_bytes())
        new={e for g in base["classes"] if g["mechanism"]=="momentos_conjuntos" for e in g["events"]}
        union=json.loads((BASE/"build/forest-joint-candidate-union.json").read_bytes())
        early=set(map(int,union["events"]))-new
        assert len(early)==8
        seen=set()
        for row,(mod,dec,src) in records():
            e=row["event"]
            if e in early:
                ns=dec.rsplit(".",1)[0]
                yield mod,f"oneJoint {ns}.region (@{dec})",[(e,0)]
                seen.add(e)
        for block in (0,1):
            for rows,(mod,dec,src) in batches(block):
                if not (BASE/"lean_suite/receipts"/(mod+".json")).is_file():continue
                entries=[(r["event"],j) for j,r in enumerate(rows) if r["event"] in early-seen]
                if entries:
                    ns=dec.rsplit(".",1)[0]
                    yield mod,f"ordinaryBook {ns}.data {len(rows)} {dec}",entries
                    seen.update(e for e,j in entries)
        for e in sorted(early-seen):
            ns=f"SparseHalfSuite.Correlated{e:06}";mod=f"Main_ForestCorrelated{e:06}Complete"
            assert (BASE/"lean_suite/receipts"/(mod+".json")).is_file()
            yield mod,f"oneJoint {ns}.region (@{ns}.terminal)",[(e,0)]
    elif family=="Dense":
        from forest_dense_hulls import families
        from forest_direct_cor_treereceipts import render
        for name,rows in families():
            decl,_=render(name,rows)
            ns=decl.rsplit(".",1)[0]
            yield name,f"clipBook {ns}.tape {len(rows)} {decl}",[(e,k) for k,g in enumerate(rows) for e in g["events"]]
    elif family=="Last":
        from forest_upper_last_shelf import catalogs as last_catalogs
        yield from last_catalogs()
    elif family=="Common":
        from forest_vector_delivery import coverage
        data=coverage()
        names=sorted(data["modules"])
        for mod in names:
            count=int(mod.rsplit("_",1)[1])
            decl=data["modules"][mod];ns=decl.rsplit(".",1)[0]
            events=[(e,k) for e,(name,k) in data["events"].items() if name==mod]
            yield mod,f"vectorBook true {ns}.tape {count} {decl}",events
    elif family in ("Fiber","Clip"):
        from forest_joint_hull_delivery import bundles as fiber_rows
        from forest_joint_clip_delivery import bundles as clip_rows
        from forest_direct_cor_treereceipts import render as clip_identity
        from forest_direct_cor_delivery import check_file
        rows_for, size = (fiber_rows,107) if family=="Fiber" else (clip_rows,628)
        for i in range(size):
            for name,rows in rows_for(i):
                decl,src=clip_identity(name,rows)
                ns=decl.rsplit(".",1)[0]
                yield name,f"clipBook {ns}.tape {len(rows)} {decl}",[(e,k) for k,g in enumerate(rows) for e in g["events"]]
    elif family in ("Cor","CorFirst","CorSecond","CorThird"):
        files={"CorFirst":"forest-upper-cor-first.json","CorSecond":"forest-upper-cor-second.json","CorThird":"forest-upper-cor-third.json","Cor":"forest-direct-cor-event-register.json"}
        path=BASE/"build"/files[family]
        original=json.loads(path.read_bytes())
        assert original["archive"]==sha256(PACKAGE.read_bytes()).hexdigest()
        for mod,table in original["tables"].items():
            file=BASE/"lean_suite"/(mod+".lean")
            assert sha256(file.read_bytes()).hexdigest()==table["source"]
            assert sha256(file.with_suffix(".olean").read_bytes()).hexdigest()==table["olean"]
        bymod=defaultdict(list)
        for e,(name,j) in original["events"].items():bymod[name].append((int(e),j))
        for name,rows in sorted(bymod.items()):
            v=original["tables"][name];decl=v["declaration"]; ns=decl.rsplit(".",1)[0];kind=v["kind"]
            if kind=="shelf":term=ns+".shelf"
            elif kind=="linked":term=f"linkedBook {v['tape']} (@{decl})"
            else:
                reader={"clip":"clipBook","fast":"fastBook","final":"finalBook"}[kind]
                term=f"{reader} {v['tape']} {v['rows']} {decl}"
            yield name,term,rows
    else:raise ValueError(family)

def generate(family,block,group):
    rows=list(catalogs(family))[block*group:(block+1)*group]
    if not rows:return
    bound=2*98886-1
    ids={}
    for i,(_,_,events) in enumerate(rows):
        for e,k in events:
            if e>bound:continue
            assert e not in ids
            assert 0<=k<65536
            ids[e]=str(i*65536+k)
    if not ids:return
    start,end=min(ids),max(ids)
    wire="/".join(ids.get(i,"") for i in range(start,end+1))
    # Preserve the receipt of each production table on regeneration. Changing a
    # dynamic cohort requires a new batch name, never silently overwriting one.
    name=f"Main_ForestArchiveUpper{family}{group:03}_{block:03}"
    ns="SparseHalfSuite.Cuts.Archive.Historical."+name.removeprefix("Main_ForestArchive")
    src="\n".join(["import Main_ForestArchiveSelected","import Main_ForestArchiveAddresses","import Main_ForestArchiveFamilyTail","import Main_ForestArchiveInstance",
        *(["import Main_ForestArchiveVectorBook"] if family in ("Common","Last") else []),
        *(["import Main_ForestArchivePackedBook"] if family=="Early" else []),
        *("import "+m for m,_,_ in rows),"namespace "+ns,"open SparseHalfSuite.Cuts SparseHalfSuite.Forest",
        "def arrays : Array (Array CertifiedBox) := #[\n "+",\n ".join(t for _,t,_ in rows)+"]",
        f'def slots := (decimalSlots "{wire}").map (Option.map (fun k=>(k/65536,k%65536)))',
        f"def book (event : ℕ) := if {start}≤event then selectedBook arrays slots (event-{start}+1) else none",
        f"def verify := upperMeasured tape book {len(ids)}",
        "theorem accepted : verify=true:=by native_decide",
        "theorem physical {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) :",
        "    ∃ l r, readForest tape=some (l,r) ∧ r.count=98886 ∧",
        f"      r.inspect book (forestRoot true)=some {len(ids)} ∧",
        "      AllLeaves (fun box e => (book e).isSome=true→MixedBox (T:ℝ) box)",
        "        (forestRoot true) (r.partition (forestRoot true)) := by",
        "  exact measured_upper book counts accepted lo hi",
        "end "+ns,"#print axioms "+ns+".accepted","#print axioms "+ns+".physical",""])
    return name,ns,src,dict(archive=sha256(PACKAGE.read_bytes()).hexdigest(),tables=[m for m,_,_ in rows],events={str(e):slot for e,slot in ids.items()},
                 source=sha256(src.encode()).hexdigest(),count=len(ids),upper=98886)

def write(family,i,chunk):
    result=generate(family,i,chunk)
    if not result:return
    name,ns,src,rec=result
    out=BASE/"build/forest-upper-books";out.mkdir(exist_ok=True)
    file=BASE/"lean_suite"/(name+".lean")
    if file.exists() and file.read_bytes()!=src.encode() and (BASE/"lean_suite/receipts"/(name+".json")).is_file():
        raise ValueError("Frozen cohort changed in "+name)
    if not file.exists() or file.read_bytes()!=src.encode():file.write_bytes(src.encode())
    (out/(name+".json")).write_bytes((json.dumps(rec,separators=(",",":"))+"\n").encode())
    print(name,len(rec["events"]),flush=True)
if __name__=="__main__":
    write(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
