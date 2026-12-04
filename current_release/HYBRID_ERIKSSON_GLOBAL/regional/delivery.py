from common import *
import re
def run():
    base=HERE.parent
    files=[*base.glob("*.md"),HERE/"RESULTS.md",base/"global"/"RESULTS.md"]
    broken=[]
    for f in files:
        for path in re.findall(r"\[[^\]\n]+\]\(([^)]+)\)",f.read_text(encoding="utf-8-sig")):
            if "://" in path or path.startswith("#"):continue
            if not (f.parent/path).exists():broken.append((f.name,path))
    assert not broken,broken
    known=[HERE/"CutMoments",HERE/"Variation",HERE/"ResidualDichotomy",base/"audit"/"RegionalUP",base/"audit"/"RegionalExample",base/"audit"/"bridge_lift",base/"structural"/"Structural",base/"global"/"GlobalN8",base/"audit"/"Global24773H3",base/"audit"/"Global24773H6"]
    if (base/"audit"/"Global24773Scope.olean").exists():known.append(base/"audit"/"Global24773Scope")
    mods={}
    for p in known:
        src=p.with_suffix(".lean");o=p.with_suffix(".olean");assert o.exists() and o.stat().st_size>0
        assert not re.search(r"(?m)^\s*(axiom\s|sorry\b|admit\b)",src.read_text(encoding="utf-8-sig"))
        mods[str(src.relative_to(base))]={"source":sha(src),"olean":sha(o)}
    doc=dict(local_links_checked=len(files),compiled_modules=mods,protected_inputs=read(HERE/"baseline.json")["input_hashes"],sha256={p:sha(base/p) for p in ("DASHBOARD.md","RESEARCH_LOG.md","NOVELTY_AUDIT.md","CERTIFIED_RESULTS.md","OPEN_OBLIGATIONS.md","NO_GO.md","MATCHING_CRITERION.md","ABLATION.md","REPRODUCE.md","receipt.json")})
    save("delivery.json",doc);print(len(files),"files with links;",len(mods),"compiled modules")
if __name__=="__main__":run()
