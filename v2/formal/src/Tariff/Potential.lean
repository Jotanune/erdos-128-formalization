import Tariff.Touch

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
namespace Potential

def a : ℝ := 8535/100000
def v : ℝ := 11586/100000
def c : ℝ := 1410/100000
def massAt (k : ℝ) := 1/2+k
def cub (k : ℝ) := 1/50 + a*k + v*k^2 + c*k^3
def topD (k : ℝ) := 2*cub k
def tilt (k : ℝ) := a*(massAt k)^2 + 2*v*(k*massAt k-topD k)*massAt k +
  3*c*(k*massAt k-topD k)^2-2*topD k*massAt k
def slope (k : ℝ) :=
  topD k*((1+v+3*c*k)*massAt k-c*topD k)-(a+2*v*k+3*c*k^2)*(massAt k)^2
def bridge (k u : ℝ) :=
  (((k-u)^2-cub k)*(1/2-u)+1/50*(1/2+u))*(massAt k)^3 +
    tilt k*((k-u)*massAt k-topD k)*(1/2-u)
def long (k : ℝ) :=
  -4*tilt k*topD k*massAt k - (tilt k-(a+v*k+c*k^2)*(massAt k)^2)^2
def room (k : ℝ) := massAt k/2-topD k
end Potential

end
end L128.Tariff

