"""Refinamiento racional del coste i y de la densidad cruzada L."""
from collections import Counter
from fractions import Fraction as F
import sys
import json
from verificar_minimo_comun import Box, I, LEVELS, guards, sign

def interior(X,Z,T,small,lower,upper,levels):
    if sign(X,Z,T,small,upper,lower) is not None:
        return True
    if levels:
        mid=(lower+upper)/2
        return (interior(X,Z,T,small,lower,mid,levels-1)
                and interior(X,Z,T,small,mid,upper,levels-1))
    def joint(i0,i1,l0,l1,level):
        if sign(X,Z,T,small,i1,i0,l0,l1) is not None:
            return True
        if level==0:
            return False
        if 35*(i1-i0)>l1-l0:
            m=(i0+i1)/2
            return joint(i0,m,l0,l1,level-1) and joint(m,i1,l0,l1,level-1)
        m=(l0+l1)/2
        return joint(i0,i1,l0,m,level-1) and joint(i0,i1,m,l1,level-1)
    # Reservar la subdivisión fina para las cajas exteriores suficientemente estrechas.
    budget=7 if X.hi-X.lo<F(1,1900) and Z.hi-Z.lo<F(1,20) else 0
    return all(joint(lower,upper,a,b,budget) for a,b in zip(LEVELS,LEVELS[1:]))

def verify(T):
    guards(T)
    todo=[(F(1,3),F(3,8),F(0),F(1),0),(F(3,8),F(46,100),F(0),F(1),0)]
    used=Counter()
    maxdepth=0
    while todo:
        a,b,c,d,level=todo.pop()
        X,Z=Box(a,b),Box(c,d)
        small=b<=F(3,8)
        why=sign(X,Z,T,small)
        if why is None and interior(X,Z,T,small,F(1,25),I,5):
            why="coste_y_cruce"
        if why:
            used[why]+=1
            maxdepth=max(maxdepth,level)
            continue
        if level>=60:
            raise ArithmeticError(f"caja exterior sin excluir {(a,b,c,d)}")
        if b-a>F(1,400)*(d-c):
            m=(a+b)/2
            todo.extend([(a,m,c,d,level+1),(m,b,c,d,level+1)])
        else:
            m=(c+d)/2
            todo.extend([(a,b,c,m,level+1),(a,b,m,d,level+1)])
    return {"umbral":str(T),"hojas_exteriores":sum(used.values()),
            "profundidad_exterior":maxdepth,"motivos":dict(used)}

if __name__=="__main__":
    print(json.dumps(verify(F(sys.argv[1])),indent=2))

