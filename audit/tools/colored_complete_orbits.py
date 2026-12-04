"""Emit universal full-population proofs only after every interval has an authenticated receipt."""
import sys,json
from colored_run_orbits import BASE,S,verified,FAMILIES
from colored_gram_orbit_tables import NS,write
def build(kind):
    limit=FAMILIES[kind][0]
    spec=json.loads((BASE/"build"/("colored-orbit-"+kind+".json")).read_bytes())
    assert spec["verified"]==spec["population"]==limit
    pos=0;names=[];lengths=[];imports=[]
    for b in spec["batches"]:
        assert b["start"]==pos and b["length"]>0
        r=verified(b["module"]);assert r and (r["olean"],r["source"])==(b["olean"],b["source"])
        prefix={"ordinary":"ordinary_","marked":"marked_","gram":"orbit_"}[kind]
        names.append(prefix+f"{pos:04}");lengths.append(str(b["length"]));imports.append("import "+b["module"])
        pos+=b["length"]
    assert pos==limit
    source,price,test,lemma={"gram":("plainColumns","gramAtlas.matches (archive.plain k) c","gramAtlas.block","gram_table_read gramAtlas"),
        "ordinary":("plainColumns","primaryCheck c (archive.plain k)","primaryBlock","primary_table_read"),
        "marked":("markedColumns","markedAtlas.matches c (archive.marked k)","markedAtlas.block","marked_table_read")}[kind]
    names+=["True.intro"]
    lines=imports+["import Main_ColoredAllOrbitRows",f"namespace {NS}","open MaskCode IntegerLedger",
        f"theorem all_{kind}_prices (cols:Array Column) (parsed:{source}=some cols):",
        f"    ∀ k:Fin {limit},∃ c,cols[k.val]?=some c ∧ {price}=true:=",
        f"  full_table cols (fun k c=>{price}) {test} ["+",".join(lengths)+"] (by decide)","    ⟨"+",".join(names)+"⟩",
        f"    ({lemma} cols parsed)",f"end {NS}",f"#print axioms {NS}.all_{kind}_prices"]
    return "\n".join(lines)+"\n"
if __name__=="__main__":
    k=sys.argv[1];write("Main_ColoredAll"+k.title()+"Prices",build(k))
