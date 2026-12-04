from edge_flags import *
def main():
    raw=np.load(HERE/"edge_flags.npz")["K"].sum(axis=1)/40320
    # row sums over root event first edge; RR edge is matching in fixed orientation.
    rho,_,_,Q,_,_,_=raw.T;rows={}
    for name,p in primals():
        u=p@rho;z=p@Q/u
        best=[(k,2*(u-2*u*u+float(n)*(1-2*u)**2-4*float(T))/(1+float(m))) for k,(m,n) in coeffs().items()]
        print(name,u,z,min(best,key=lambda q:q[1]),flush=True)
        rows[name]=dict(rho=u,z=z,projected=best)
    localout("profiles.json",rows)
if __name__=="__main__":main()
