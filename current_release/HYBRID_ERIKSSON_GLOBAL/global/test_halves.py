from rank_master import *
for value in sys.argv[1:]:
    b=F(value)
    for k in ("GUL","GUR"):master(k,b,2)
