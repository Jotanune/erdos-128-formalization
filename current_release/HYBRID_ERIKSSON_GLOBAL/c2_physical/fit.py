from master import *
def solve(k):
    st=time.monotonic();front=read(REG/"frontier.json");o=k.split(".")[0] if "/" in k else None
    if o:
        b=[tuple(map(F,a)) for a in front[o][k]];cs=dict(box=b,origin=o,members=[k])
    else:cs=domains()[k];b=cs["box"]
    labs,lib,bank=columns6(k,cs,b)
    pathid=cs.get("members",[k])[0]
    if "/" in pathid:
        tile=pathid.split("/")[0];org=tile.split(".")[0]
        for n in ("round3_cuts_patch_"+org+"_any.json","round3_cuts_tile_"+tile+"_any.json"):
            path=REG/"retarget_sources"/n
            if path.exists():
                tag=("retarget",n);cert=dict(read(path),box_override=b)
                v=dual.verify(cert,True);bank[tag]=v
                labs.append(tag);lib=np.vstack((lib,np.asarray(v,dtype=float)*1e-14))
    options=list(rows(b));labels=[("exchange",l) for l,v in options]
    allcols=labs+labels;allv=np.vstack([lib,np.stack([a for _,a in options])])
    bi=min(range(len(labs)),key=lambda i:lib[i].max() if labs[i] in bank else float("inf"))
    tag=labs[bi];anchor=lib[bi];ma=max(anchor)
    nm=np.max(np.abs(allv),axis=1);nm[nm<1e-16]=1
    for idx,l in enumerate(labs):
        if l in bank:nm[idx]=max(float(max(allv[idx])),1e-16)
    R=np.maximum(allv/nm[:,None],-300)
    # Fix one nearly negative archive certificate, improve it by a nonnegative amount of each other row.
    # Bounded transformed target retains a pointwise upper bound on the same certificate.
    obj=np.maximum(anchor/ma,-1e3)
    chosen=set(i for i,t in enumerate(allcols) if t in bank and i!=bi)
    chosen.update(len(labs)+j for j,(l,z) in enumerate(options) if l[0]==3 and l[1]==6 and l[2]==5 and l[3]=="0")
    trace=[];co=catalog(clip(b),"E");co.update(hparams());p=None
    for it in range(80):
        ids=np.array(sorted(chosen),dtype=int);a=R[ids]
        # All 1031 host types are present in every solve. Primal LP has exactly 1031 variables.
        sol=linprog(-obj,A_ub=sparse.csr_matrix(-a),b_ub=np.zeros(len(ids)),A_eq=np.ones((1,1031)),b_eq=[1.],
                 bounds=(0,None),method="highs-ipm",options={"time_limit":20,"threads":1,"ipm_optimality_tolerance":1e-10,"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not sol.success:
            sol=linprog(-obj,A_ub=sparse.csr_matrix(-a),b_ub=np.full(len(ids),2e-8),A_eq=np.ones((1,1031)),b_eq=[1.],
                 bounds=(0,None),method="highs-ds",options={"time_limit":25,"threads":1})
        if not sol.success:trace.append(dict(status=sol.message));break
        p=np.maximum(0,sol.x);p/=sum(p);dualw=np.maximum(0,-sol.ineqlin.marginals)
        sl=R@p;ub=max(obj+dualw@a);trace.append(dict(upper=float(ub*ma),normalized=float(ub),minimum=float(min(sl)),rows=len(ids)))
        if ub< -1e-7:
            exact=np.array([F(int(q),10**14) for q in bank[tag]],dtype=object)
            weights=[[tag,"1"]];base,ex=decks()
            for j in np.flatnonzero(dualw>0):
                ii=ids[j];tg=allcols[ii];wt=F(str(ma*dualw[j]/nm[ii])).limit_denominator(10**26)
                if wt==0:continue
                if tg in bank:c=np.array([F(int(q),10**14) for q in bank[tg]],dtype=object)
                elif tg[0]=="exchange":c=keyvec(tg[1],base,ex)
                else:c=cert_column(tg,b,co)
                exact+=wt*c;weights.append([tg,str(wt)])
            if max(exact)<0:
                (D/("cert_"+fname(k)+".json")).write_text(json.dumps(dict(key=k,box=b,exact_max=max(exact),weights=weights),default=str),encoding="utf-8")
                print("CLOSED",k,max(exact),flush=True);break
        new=[u for u in np.argsort(sl) if u not in chosen and u!=bi and sl[u]< -2e-8][:30]
        if not new:break
        # Keeping active constraints avoids the highly redundant all-rows tableau.
        if len(chosen)>220:
            old_best=sorted([(dualw[j],ids[j]) for j in range(len(ids))],reverse=True)[:170]
            chosen=set(x for w,x in old_best)
        chosen.update(new)
    obj=dict(key=k,anchor=tag,anchor_bound=ma,trace=trace,seconds=time.monotonic()-st)
    (D/("fit_"+fname(k)+".json")).write_text(json.dumps(obj,default=str),encoding="utf-8")
    if p is not None:np.save(D/("fit_"+fname(k)+"_phi.npy"),p)
    print("FIT",k,ma,trace[-1],obj["seconds"],flush=True)
if __name__=="__main__":
    for key in sys.argv[1:]:solve(key)


