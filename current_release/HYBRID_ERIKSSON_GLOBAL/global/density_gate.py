from density_split import *
sys.path.insert(0,str(D.parent/"audit"/"pydeps"))
import verify_cross_and_graphons as vk
def main():
    H,Q=density_tables();z={};start=time.monotonic();w=weights();n=sum(w);w=[v/n for v in w];rec=rd("density_split.json")
    for nm,A in (("C5",vk.make_c5()),("Asymmetric7",vk.make_asym7())):
        p=vk.exact_blowup_p8(A,graphs()[8][0]);rho=F(sum(map(sum,A)),len(A)**2)
        hh=H.astype(object)@p;qq=Q.astype(object)@p
        err=[v-rho*u for v,u in zip(qq,hh)];assert set(err)=={0} and sum(hh)==28 and sum(qq)==rho*28
        z[nm]=dict(rho=str(rho),patterns=38,residual="0")
    hh=H.astype(object)@w;qq=Q.astype(object)@w;l=rec["low_type"];h=rec["high_type"];m=F(rec["split"])
    assert (qq[l]-m*hh[l])/28==F(rec["low_slack"])<0
    assert (m*hh[h]-qq[h])/28==F(rec["high_slack"])<0
    write("density_gate.json",dict(exact=z,dstar_sep=True,seconds=time.monotonic()-start))
if __name__=="__main__":main()
