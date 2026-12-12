import Paths.Recipes

namespace L128.Paths.Plan
open Digits Digits.Expr
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Coefs.cr (h : Coefs) : Expr :=
  -h.t4*(h.p0^2)

def Coefs.cx (h : Coefs) : Expr :=
  h.lx - h.t1*(3*h.G^2) - h.t4*(-2*h.p0^2+2*h.p0*h.p2)

def Coefs.cy (h : Coefs) : Expr :=
  h.ly - h.t1*(-6*h.G^2) + h.t2*((h.U1-h.U2+h.U3)*h.S^2) - h.t4*(-2*h.p0*h.p2+h.p2^2/2) - h.t5*(2*h.alt^2)

def Coefs.cz (h : Coefs) : Expr :=
  h.lz - h.t1*(-6*h.G^2-12*h.A*h.G) - h.t4*(-4*h.p0*h.p1-2*h.p0*h.p2+2*h.p0*h.p3+h.p2^2/2) - h.t5*(-2*h.alt^2)

def Coefs.cu (h : Coefs) : Expr :=
  h.lu - h.t1*(3*h.A^2) - h.t4*(-2*h.p0*h.p3)

def Coefs.ca (h : Coefs) : Expr :=
  -h.t1*(3*h.G^2) + h.t2*(-(h.U1-h.U2+h.U3)*h.S^2) - h.t4*(-h.p2^2/2) - h.t5*(-2*h.alt^2) - h.t3

def Coefs.cb (h : Coefs) : Expr :=
  -h.t1*(18*h.G^2+6*h.V*h.G+12*h.A*h.G) + h.t2*(-2*h.U1*h.A*h.S+h.U2*(2*h.S*h.A+h.S^2)-h.U3*(2*h.S*h.A-h.S^2)) - h.t4*(-2*h.p1^2-2*h.p1*h.p2-3*h.p2^2/2+h.p2*h.p3) - h.t5*(4*h.alt+2*h.alt^2)

def Coefs.cc (h : Coefs) : Expr :=
  -h.t1*(6*h.A^2+6*h.G^2+24*h.A*h.G) + h.t2*(2*h.U3*h.S*h.A) - h.t4*(-2*h.p1*h.p2+2*h.p1*h.p3+h.p2*h.p3) - h.t5*(-4*h.alt)

def Coefs.cm (h : Coefs) : Expr :=
  -h.t1*(-6*h.A^2-6*h.V*h.A-18*h.A*h.G) + h.t2*(h.U1*h.A^2-h.U2*(h.A^2+2*h.S*h.A)) - h.t4*(-2*h.p1*h.p3-2*h.p2*h.p3+h.p3^2/2) - h.t5*(2)

def Coefs.ch (h : Coefs) : Expr :=
  -h.t1*(-6*h.A^2) - h.t4*(h.p3^2/2) - h.t5*(-2)

def Coefs.cw (h : Coefs) : Expr :=
  -h.t1*(h.V^2+3*h.A^2) + h.t2*(h.U2*h.A^2) - h.t4*(-h.p3^2/2) - h.t5*(-2)

def Coefs.crr (h : Coefs) : Expr :=
  h.lrr - h.t1*(6*h.G^2) - h.t4*(2*h.p0*h.p1)

def Coefs.crx (h : Coefs) : Expr :=
  -h.t1*(-15*h.G^2-6*h.A*h.G) + h.t2*(-h.U3*h.S^2) - h.t4*(h.p1^2+2*h.p1*h.p2)

def sumlow (p : Coefs) : Expr := p.ca+p.cb+p.cc
def leading (p : Coefs) : Expr :=
  α*β^2*(β*p.cx+α*p.crx+α*(p.cy+p.cz))+2*α^3*β*sumlow p
def missing (p : Coefs) : Expr :=
  α*β^3*p.crr+β^4*p.cr+leading p-α^3*β*sumlow p

def L (b : Bool) : Expr := leading (setup b)
def Y (b : Bool) : Expr := α*β^3*(setup b).cy
def Z (b : Bool) : Expr := α*β^3*(setup b).cz
def D (b : Bool) : Expr := α*β^3*(setup b).ca
def E (b : Bool) : Expr := α*β^3*(setup b).cb
def F (b : Bool) : Expr := α*β^3*(setup b).cc
def minor₂ (b : Bool) : Expr := L b*D b-Y b^2/4
def minor₃ (b : Bool) : Expr :=
  L b*D b*F b+(Y b*E b*Z b-L b*E b^2-D b*Z b^2-F b*Y b^2)/4

def stripped (b : Bool) : Bool :=
  let p:=setup b
  check (2^4096) p.cm && check (2^4096) p.ch && check (2^4096) p.cw &&
    check (2^4096) p.cu && check (2^4096) (missing p)

set_option maxHeartbeats 0 in
theorem cancellation (b : Bool) : stripped b = true := by
  cases b <;> decide +kernel

end L128.Paths.Plan
#print axioms L128.Paths.Plan.cancellation
