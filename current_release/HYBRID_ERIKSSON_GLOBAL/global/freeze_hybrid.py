from official_rank import export
from verify_hybrid import run
from common import *
def main():
    b=F(sys.argv[1]);f=export(b,"GU");r=run(f);r["decimal"]=float(F(r["maximum"]))
    write(f"global_reweight_{b.numerator}_{b.denominator}_receipt.json",r)
    print("hybrid verified",r["decimal"],r["cert_sha256"])
if __name__=="__main__":main()
