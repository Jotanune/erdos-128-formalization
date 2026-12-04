from retarget import *
# Historical modules read three certificates relative to their directory during import.
_previous=Path.cwd()
try:
    os.chdir(ARCH)
    from round2_contractors import squeeze
    from round2_geometry import split
finally:
    os.chdir(_previous)
def work():
    raw,aux=dual.data();fn=compiled(raw,aux);front=read(HERE/"frontier.json");td=HERE/"retarget_sources"
    short=sorted(td.glob("*.json"));models={};out={};start=time.monotonic()
    def model(path):
        if path not in models:
            try:models[path]=Fast(path,raw,aux,fn)
            except (TypeError,AssertionError,ValueError):models[path]=None
        return models[path]
    for root in sorted(front,key=lambda k:len(front[k])):
        sample=front[root];common=[td/("round3_cuts_patch_"+root+"_any.json")]
        # Previous complete coverage used only sources already negative on their original domain.
        # Add nearby proof templates and new tile proposals independently of their status at the hull.
        common+=list(ARCH.glob("round3_cert_tile_"+root+".*_any.json"))+list(ARCH.glob("round3_cert_patch_"+root+"_any.json"))
        bykey={};scores=[]
        for k,b in sample.items():
            b=dual.decode(b);core=squeeze(b);bykey[k]=(b,core)
            if core is None:scores.append((-1.,k));continue
            pp=common+[td/("round3_cuts_tile_"+k.split("/")[0]+"_any.json")];ms=[model(p) for p in pp if p.exists()];ms=[m for m in ms if m]
            if ms:
                eq=fn(core);scores.append((min(m.top(eq) for m in ms),k))
        proofs={};nchecked=0;fragments=[]
        for sc,k in sorted(scores)[:min(12,len(scores))]:
            b,core=bykey[k];pp=common+[td/("round3_cuts_tile_"+k.split("/")[0]+"_any.json")];ms=[model(p) for p in pp if p.exists()];ms=[m for m in ms if m]
            def visit(b,lev):
                core=squeeze(b)
                if core is None:return dict(guard="contractors")
                if not ms:return None
                eq=fn(core);q=sorted((m.top(eq),i) for i,m in enumerate(ms))
                if q[0][0]<-1e-14:
                    ans=ms[q[0][1]].exact(core)
                    if ans:return dict(source=ms[q[0][1]].name,core=core,upper=ans["bound"])
                if not lev:return None
                # Choose a split by its worse symbolic upper, testing both child boxes round-trip.
                choices=[]
                for ax in range(4):
                    if core[ax][0]==core[ax][1]:continue
                    halves=split(core,ax);est=[]
                    for piece in halves:
                        eq0=squeeze(piece,1)
                        if eq0 is None:est.append(-1.);continue
                        e=fn(eq0);est.append(min(m.top(e) for m in ms))
                    choices.append((max(est),sum(est),ax))
                if not choices:return None
                v,_,ax=min(choices)
                if v>=q[0][0]*(1+1e-7)+1e-15:return None
                results=[]
                for child in split(core,ax):
                    z=visit(child,lev-1);results.append(z)
                if all(z is not None for z in results):return dict(axis=ax,core=core,children=results)
                if lev==3 and any(results):fragments.append(dict(leaf=k,core=core,axis=ax,children=results))
            z=visit(b,3);nchecked+=1
            if z:proofs[k]=z
        out[root]=dict(boxes=len(sample),ranked=len(scores),refined=nchecked,closed=proofs,fragments=fragments)
        save("refine.json",out);print(root,len(sample),nchecked,len(proofs),len(fragments),round(time.monotonic()-start),flush=True)
if __name__=="__main__":work()
