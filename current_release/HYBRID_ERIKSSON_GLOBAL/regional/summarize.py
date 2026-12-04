from disintegrate import witnesses
from catalog import *
def main():
    adv=read(HERE/"adversaries.json");f=read(HERE/"frontier.json")
    hashes={}
    for name,w,b in witnesses():
        p,d=phi_for(w);v=tuple(F(int(j),d) for j in p);key=hashlib.sha256(",".join(map(str,v)).encode()).hexdigest();hashes[name]=key
    compact={fam:(min(r["rows"][fam]["negative"] for r in adv.values()),max(r["rows"][fam]["negative"] for r in adv.values())) for fam in ("UPT","crown","bern")}
    from joint import density
    from round3_xy_sdp import decode
    bands={o:[min(density(decode(b))[0] for b in a.values()),max(density(decode(b))[1] for b in a.values())] for o,a in f.items()}
    save("summary.json",dict(files=len(adv),distinct=len(set(hashes.values())),hashes=hashes,violation_range=compact,outer_density=bands,remaining={k:len(v) for k,v in f.items()}))
if __name__=="__main__":main()
