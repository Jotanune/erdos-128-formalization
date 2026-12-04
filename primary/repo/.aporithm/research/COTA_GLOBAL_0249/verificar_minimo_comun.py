"""Cobertura racional del corte óptimo, sin LP ni malla de grafos."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import argparse
import sys
import json

sys.path.insert(0, str(Path(__file__).resolve().parent / "CERTIFICADO_024889"))
from momentos_de_precio_y_cuota import Interval as Box

I = F(2,47)
R = F(3197,10000)
T_DEFAULT = F(307,12500)
HALF = F(1,2)
TILT = F(1,42)
J_MIN = F(1,25)/(1-TILT)**2
P = (R-TILT*TILT/2)/(2*(1-TILT*TILT))

def psi(v,small):
    return 3*v*v/2-5*v/4+F(9,32) if small else v*(HALF-v)/2

def guards(T):
    assert T>F(3,125) and T>F(3,128) and F(9,16)*I<T and I/2<T
    # En x>=.46 la cantidad 4T(1-x)^2+T-I-psi(x) crece.
    f=F(46,100)
    assert 4*T*(1-f)**2+T-I-psi(f,False)>0
    assert -8*T*(1-f)+f-F(1,4)>0
    assert R/2>3*I

def sign(x,z,T,small,cap=I,floor=F(1,25),Llo=F(0),Lhi=F(1)):
    y=1-x
    xy=Box(x.lo*(1-x.lo),x.hi*(1-x.hi))
    p=HALF/y
    q=1-p
    h=x/y
    psi_max=psi(x.lo,small)
    psi_min=psi(x.hi,small)
    j0=4*T*y**2
    j1=Box(min(I,I+psi_min-T),min(I,I+psi_max-T))
    width=j1-j0
    if width.hi<0:
        return "energia_del_lado"
    # Interpolación convexa; evita perder la dependencia si z está cerca de 1.
    j=Box(
        min((1-z.lo)*j0.lo+z.lo*j1.lo,(1-z.hi)*j0.lo+z.hi*j1.lo),
        max((1-z.lo)*j0.hi+z.lo*j1.hi,(1-z.hi)*j0.hi+z.hi*j1.hi))
    mu=j/y**2
    mu=Box(max(mu.lo,4*T),mu.hi)
    if mu.hi<mu.lo:
        return "energia_del_lado"
    r=2*mu
    sig=(mu*(1-2*q)-T/y**2)/q
    # Contraste 70.1 opcional; jamás se impone Z>=0 sin demostrarlo.
    if sig.hi<0 and (mu-4*T+(4*T+mu)**2/(1+4*T)-r**2).hi<0:
        return "momento_puro"
    imin=max(floor,T+j.lo-psi_max)
    if imin>cap:
        return "coste_del_corte"
    P = R/2
    if imin>J_MIN:
        P=(R-TILT*TILT/2)/(2*(1-TILT*TILT))
    if imin+xy.lo*Llo>P:
        return 'densidad_del_cruce'
    P=min(P,max(3*cap,cap+xy.hi*Lhi))
    t=(T-cap+j)/(y**2*q)
    delt=h/2-t
    cb=(P-cap-xy/2)/y**2
    C=(cb+delt+(r+sig)*q)/p
    B=max(0,(r+sig-8*T*p).hi)
    # 4 n^2 + (4(r-q)-B)n <= r sigma.
    coef=4*(r-q).lo-B
    top=(r*sig).hi
    low,high=0,q.hi
    if coef>=0 and top<0 or coef<0 and top < -coef**2/16:
        return 'varianza'
    for _ in range(18):
        mid=(low+high)/2
        if 8*mid+coef>0 and 4*mid**2+coef*mid>=top:
            high=mid
        else:
            low=mid
    loss=max(0,C.hi)*high
    defect=((r*delt).hi+loss)/h.lo
    if defect<0:
        return 'energia_negativa'
    gap=(-delt-cb).lo
    dmax=max(q.hi,(h/2+delt).hi)
    den=1-(P-imin)/xy.lo
    # Tomar una raíz de X que minimice (mu-l_x)/(1-s_x).
    if den>0 and mu.lo-q.hi*dmax>defect/den and gap>q.hi*defect/den:
        return "vecindad"
    # Var(d) y c<=h-t en {d>=r}, siempre que r>=q.
    variance=top+B*high
    if variance<0:
        return 'varianza'
    k=max(0,(h/2+delt-r).hi)
    lhs=r.lo*gap-loss-variance
    if (r-q).lo>=0 and gap>0 and lhs>0 and 4*lhs**2>k*k*variance:
        return "covarianza"
    if r.lo<=2*defect:
        return None
    # Una cota racional superior de la raíz, redondeada hacia arriba.
    def sqrt_upper(value):
        scale=10**12
        return F(1+isqrt(value.numerator*scale**2//value.denominator),scale)
    sd=sqrt_upper(variance)
    imbalance=min(1,(2*defect+sd)/r.lo)
    pure_s=(r+sig).lo
    root_den=mu.lo-q.hi*dmax
    imbalance_factor=None
    if pure_s>0 and root_den>0:
        # Cada lado de la partición de Y permite una retirada proporcional.
        neg_coeff=max(2/pure_s,(1-2*q.lo)/root_den,1/mu.lo)
        pos_bound=max(0,sig.hi)/pure_s
        imbalance=min(imbalance,pos_bound+neg_coeff*defect)
        imbalance_factor=(pos_bound,neg_coeff)
    prob=variance/(variance+(r-q).lo**2) if (r-q).lo>0 else F(1)
    positive=2*max(0,delt.hi)/h.lo+prob+2*max(0,cap-imin)/(xy.lo)
    t_hi=(h/2-delt).hi
    cap_tail=(max(0,C.hi)+max(0,t_hi))*high/q.lo
    positive=min(positive,2*(min(1,F(3,8)/y.lo)*max(0,delt.hi)+cap_tail)/h.lo)
    density=min(Lhi,(P-imin)/xy.lo)
    abs_site=min(1,max(0,1+2*positive-2*Llo))
    if pure_s>0:
        imbalance=min(imbalance,max(0,1-2*Llo+2*max(0,sig.hi)/pure_s))
    centered=(r*(HALF-Llo)).hi+sqrt_upper(variance*abs_site)/2
    if centered<0:
        return 'energia_negativa'
    defect=min(defect,centered)
    bias=min(abs_site,2*positive+imbalance)
    # B es bipartito. Su masa orientada b cumple b>=r-2J.
    # (b-4J)^2/b crece si b>4J.
    if r.lo<=6*defect:
        return None
    purity=2*(r.lo-6*defect)**2/(r.lo-2*defect)
    a=max(0,imin-j.hi,T-psi_max)
    gain=max(0,4*a*a/xy.hi, a-3*x.hi*imbalance/32,
             a*max(0,1-sd/r.lo)-3*x.hi*defect/(16*r.lo))
    if imbalance_factor:
        v0,v1=imbalance_factor
        gain=max(gain,a*max(0,1-v0)-3*x.hi*v1*defect/32)
    contrast=purity-imbalance*bias
    cut_upper=2*(P-imin)/xy.lo-4*(mu.lo-defect)/h.hi-4*gain/xy.hi
    coupled=2*density*(1-imbalance)+imbalance*(1+2*positive)-4*(mu.lo-defect)/h.hi-4*gain/xy.hi
    if mu.lo>=defect and (contrast>cut_upper or purity>coupled):
        return "corte_dos_referencias"
    # Convertir el corte aleatorio en mitades exactas del original.
    # La media de su desequilibrio se acota empleando la MISMA densidad cruzada.
    if mu.lo>=defect:
        # E i_ref <= a - gain + y²J + xy L/2 - xy/4 (purity - M E|h|).
        # E |Delta| <= y M + x E|h|. Sustituir E|h| = 1+2A-2L.
        # El coeficiente neto de L decide cuál de sus dos extremos se emplea.
        cost_bias=max(0,P-4*T)
        a_hi=max(0,cap-j.lo)
        constant=a_hi-gain+y.hi**2*defect-xy.lo*purity/4+cost_bias*y.hi*imbalance
        phi=xy.hi*imbalance/4+cost_bias*x.hi
        L_hi=min(1,density)
        # L>=0; el signo de xy/2-2phi es evaluado tras tomar extremos.
        adjusted=constant+phi*(1+2*positive)+max(0,xy.hi/2-2*phi)*L_hi
        if adjusted<2*T:
            return "mitad_del_corte"
    # Segunda elección del sitio u: probabilidad proporcional a su grado en Y.
    # Al borrar 2*j_b de masa orientada, la norma al cuadrado
    # del bloque transformado baja por lo menos en 2*r*j_b/dmax.
    weighted_purity=2*(r.lo-6*defect)**2/r.lo
    if 2*dmax>=r.hi and 2*defect<dmax:
        weighted_purity=max(weighted_purity,
            2*(r.lo-6*defect)**2/(r.hi*(1-2*defect/dmax)))
    positive_defect=(mu.hi*max(0,delt.hi)+loss)/h.lo
    weighted_bias=min(1,(4*positive_defect+2*defect)/r.lo)
    weighted_x_cost=3*x.hi*defect/(16*r.lo)
    weighted_contrast=weighted_purity-imbalance*weighted_bias
    if mu.lo>=defect:
        cost=weighted_x_cost+y.hi**2*defect+min(P-imin,xy.hi*density)/2
        cost-=xy.lo*max(0,weighted_contrast)/4+xy.hi*min(0,weighted_contrast)/4
        if cost<imin:
            return "raiz_por_grado"
        skew=min(1,y.hi*imbalance+x.hi*weighted_bias)
        price=max(0,P-4*T)
        zstar=min(skew,price/(4*T))
        if cost+price*zstar-2*T*zstar*zstar<2*T:
            return "mitad_raiz_por_grado"
    # Minimo m de J_b: la misma cantidad gobierna el bloque bipartito y XX.
    for index in range(8):
        m0,m1=defect*index/8,defect*(index+1)/8
        max_x_degree=3*x.hi/16
        a_upper=max(0,cap-j.lo)
        bx=max_x_degree*defect+min(0,2*a_upper-max_x_degree)*m0
        bx=max(0,bx)
        if 2*m0>=dmax:
            return None
        minimum_purity=2*(r.lo-2*m1-4*defect)**2/(r.hi*(1-2*m0/dmax))
        corrected_M=imbalance
        if pure_s>0:
            relative_rest=max(1-F(3,8)/y.lo,r.lo/(2*(r+sig).hi))
            if relative_rest>q.hi:
                factor=1-q.hi/relative_rest
                m_top=(sig.hi-2*factor*m0)/(pure_s if sig.hi-2*factor*m0>=0 else (r+sig).hi)
                if 2*Llo-1>m_top:
                    continue
                corrected_M=min(corrected_M,max(0,1-2*Llo+2*max(0,m_top)))
        cross_save=minimum_purity-corrected_M*weighted_bias
        upper=bx/r.lo+y.hi**2*defect+min(P-imin,xy.hi*density)/2
        upper-=xy.lo*max(0,cross_save)/4+xy.hi*min(0,cross_save)/4
        zmax=min(1,y.hi*corrected_M+x.hi*weighted_bias)
        price=max(0,P-4*T)
        zcrit=min(zmax,price/(4*T))
        if upper>=imin and upper+price*zcrit-2*T*zcrit**2>=2*T:
            return None
    return "minimo_comun"

LEVELS=tuple(map(F,['0','0.46','0.474','0.48','0.484','0.488','0.492','0.5','1']))

def classify(x,z,T,small):
    result=sign(x,z,T,small)
    if result is not None:
        return result
    def cover(floor,cap,depth):
        if sign(x,z,T,small,cap,floor) is not None:
            return True
        if depth==0:
            return all(sign(x,z,T,small,cap,floor,lo,hi) is not None
                       for lo,hi in zip(LEVELS,LEVELS[1:]))
        mid=(floor+cap)/2
        return cover(floor,mid,depth-1) and cover(mid,cap,depth-1)
    lo=F(1,25)
    mid=(lo+I)/2
    if cover(lo,mid,4) and cover(mid,I,4):
        return "subdivision_del_coste"
    return None

def verify(T):
    guards(T)
    data=Counter()
    stack=[(F(1,3),F(3,8),F(0),F(1),0),(F(3,8),F(46,100),F(0),F(1),0)]
    while stack:
        a,b,u,v,depth=stack.pop()
        reason=classify(Box(a,b),Box(u,v),T,b<=F(3,8))
        if reason:
            data[reason]+=1
            data['profundidad']=max(data['profundidad'],depth)
            continue
        if depth==60:
            raise ArithmeticError(f'caja abierta x={float(a):.10f}, xi={float(u):.10f}')
        if (b-a)>F(1,400)*(v-u):
            m=(a+b)/2
            stack.extend([(a,m,u,v,depth+1),(m,b,u,v,depth+1)])
        else:
            m=(u+v)/2
            stack.extend([(a,b,u,m,depth+1),(a,b,m,v,depth+1)])
    return dict(umbral=str(T),**data)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('umbral',nargs='?',type=F,default=T_DEFAULT)
    print(json.dumps(verify(parser.parse_args().umbral),indent=2))
