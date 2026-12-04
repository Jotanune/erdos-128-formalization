from official_rank import check
from cross_cert import gate
from salvage_lean import build
from fractions import Fraction
import sys
if __name__=="__main__":
    b=Fraction(sys.argv[1]);check(b);build(b);gate(b)
