"""Bind the two historical statements to their primary sources and exact Lean statements."""
from hashlib import sha256
import json
import sys
from pathlib import Path
from catalogue_review_records import INDEX, reference
from catalogue_selected_support import pin_ref
from density_purchases_receipt import hash_file, module_proofs, require

ROOT = Path(__file__).resolve().parents[1]
TYPE_REGISTER = "4696d79de8aa6fb77d41d29a55eaa46b72d35f46f21b6a7f58d2d19e482a8af1"
MODULES = ["Main_HistoricalAtom"+k for k in ("Attach","Fibre","Neighbour","Scalar")]
MODULES += ["Main_HistoricalCheap"+k for k in ("Complete","Concentration","Double","Jensen","Lottery","Marks",
                                               "Means","Prices","Range","Reduction")]
PROOFS = {
    "MONEST-IS07":["ffdc9d22a4f80da5bfd6d417eeb4f61a99777600f863ffd4e1caf6fe7cbe83d7",
                   "c9ffc6b1eca473bbe2b405488b60d03369d0160d9fd25533a5dc17616d28d734"],
    "MONCOT-CUT380":["494faab906272b8feed529863221a1bbea6891a9217deca8c884e8e9b737a557",
                     "b577e4458eb54ee9b3a5ffbed40ab16cf86995ab82cae5aaf356d861543e07b9"],
}
NAMES = {"MONEST-IS07":["SparseHalfSuite.HeavyFibre.heavy_atom","SparseHalfSuite.HeavyFibre.heavy_fibre"],
         "MONCOT-CUT380":["SparseHalfSuite.CheapHistorical.cut_three_eightieths"]}
ATOM_MEMBERS = ["bdcc2c1bec960ebd4bc767b9ec6a8dc59b8140f6693daf5399be0e9bba0c57d0",
                "94c53e0c46a3ef51a9eb02ef917da5689dfe188ed7e8e721b72b794a39ae19c8"]

def independent_dependencies(rebuild=False):
    import lean_legacy_replay as runner
    desk = ROOT/"build/historical-atom-replay"
    prior = runner.WORK
    result = {}
    endpoints = {"Main_HistoricalCheapComplete","Main_HistoricalAtomFibre"}
    parents = {name:set() for name in MODULES if name not in endpoints}
    for name in parents:
        src=ROOT/"lean_suite"/(name+".lean")
        imports={line.removeprefix("import ").strip() for line in src.read_text("utf8").splitlines() if line.startswith("import ")}
        parents[name]=imports & parents.keys()
    from graphlib import TopologicalSorter
    try:
        runner.WORK=desk
        for name in TopologicalSorter(parents).static_order():
            if rebuild:
                runner.reproduce(name)
            require(runner.certificate(name,runner.inputs(name)),name+" independent replay")
            note=desk/(name+".independent.json")
            r=json.loads(note.read_bytes())
            result[name]=dict(source=r["source"],object=r["object"],imports=r["imports"],receipt_sha256=hash_file(note),log=r["log"])
    finally:
        runner.WORK=prior
    return result

def build(replay=False):
    types, modules = module_proofs(MODULES)
    raw = json.dumps(types,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()
    require(len(types)==33 and sha256(raw).hexdigest()==TYPE_REGISTER, "Historical proof headers changed")
    records = {r["id"]:r for r in json.loads(INDEX.read_text("utf-8-sig"))["records"] if r["id"] in PROOFS}
    require(records.keys()==PROOFS.keys(),"Primary record count")
    entries = {}
    for key in PROOFS:
        row=records[key]
        refs=[reference(r) for r in row["fuentes"]]
        require([r["sha256"] for r in refs]==PROOFS[key],key+" primary hashes")
        require(all(hash_file(Path(r["path"]))==r["sha256"] for r in refs),key+" primary bytes")
        entries[key]=dict(statement=row["enunciado"],primary=refs,lean_endpoints={q:types[q] for q in NAMES[key]},
            external_mathematical_hypotheses=[],axioms=["propext","Classical.choice","Quot.sound"])
    cards=json.loads((ROOT/"build/catalogue-claim-cards.json").read_bytes())["cards"]
    refs=cards["checkpoint/IS07"]["listed_sources"]
    require([r["sha256"] for r in refs]==ATOM_MEMBERS,"Individual atom evidence")
    entries["MONEST-IS07"]["primary_exchange_records"]=[pin_ref(r) for r in refs]
    return dict(result="verified",lean="4.21.0",type_register_sha256=TYPE_REGISTER,types=types,modules=modules,records=entries,
                independent_dependency_replays=independent_dependencies(replay))

if __name__=="__main__":
    result=build(replay="--replay" in sys.argv)
    (ROOT/"build/historical-atom-and-cheap-cut.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n","utf8",newline="\n")
    print(f"{len(result['records'])} primary records, {len(result['modules'])} modules, {len(result['types'])} checked types")
