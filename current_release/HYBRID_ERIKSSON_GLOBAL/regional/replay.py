from common import *
from round3_frontier import reconstructed
from round3_transfer import dataset
from round3_xy_sdp import decode,targets
def run():
    began=time.monotonic();z=reconstructed(True);archive=read(ARCH/"round4_verified_coverage.json")
    assert z["remaining"]==archive["remaining"] and len(z["proofs"])==17
    g=dataset();fr={o:{key:g[o][key] for key in members} for o,members in z["remaining"].items()}
    assert len(fr)==16 and sum(map(len,fr.values()))==3208
    for k,data in z["proofs"].items():assert data["bound"]<0 and archive["r3_duals"][k]["sha256"]==data["sha256"]
    assert read(PROJECT/"checkpoint4_audit"/"cp4_broken_historical_leaves.json")==[]
    save("frontier.json",fr)
    save("baseline.json",dict(seconds=time.monotonic()-began,roots={o:len(a) for o,a in fr.items()},proofs=z["proofs"],input_hashes={k:sha(ARCH/k) for k in ("pending_123.json","round2_survivors.json","round3_verified_coverage.json","round4_verified_coverage.json")}))
if __name__=="__main__":run()

