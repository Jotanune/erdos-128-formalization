"""Generate compressed-orbit checks with an explicit kernel proof of equivalence."""
from colored_gram_orbit_tables import NS
def chunk(kind,lo,n):
    if kind=="ordinary":
        f="columnBlock IntegerLedger.plainColumns primaryBatched";g="primaryBlock";theorem="batched_plain_blocks"
    elif kind=="marked":
        f="columnBlock IntegerLedger.markedColumns compressedMarked";g="markedAtlas.block";theorem="fast_mark_blocks"
    else:raise ValueError(kind)
    head=f"{kind}_computed_{lo:04}";name=f"{kind}_{lo:04}"
    return "\n".join([("import Main_ColoredPrimaryBatches" if kind=="ordinary" else "import Main_ColoredEfficientOrbits"),f"namespace {NS}",
        f"theorem {head} : {f} {lo} {n}=true := by native_decide",
        f"theorem {name} : {g} {lo} {n}=true := by rw [←{theorem}];exact {head}",
        f"end {NS}",f"#print axioms {NS}.{head}",f"#print axioms {NS}.{name}"])+"\n"
