from rank_master import *
for value in sys.argv[1:]:
    b=F(value);history=master("A",b,3)
    v=rd(f"master_A_{b.numerator}_{b.denominator}_receipt.json")
    if F(v["ceiling"])>=0:break
