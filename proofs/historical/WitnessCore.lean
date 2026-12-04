import Init
namespace Witness
/-- Each row mask stores bit j at position stride*j. The coefficient of
X^(n-1) in row(X)·Σ x_j X^(n-1-j) is its neighbor sum.
Base X exceeds the sum of all capacities in doubled units of occupancy. -/
def pack (base : Nat) (xs : List Nat) := xs.foldl (fun a v => a*base+v) 0

def check (stride : Nat) (caps x rows : List Nat) (num den : Nat) : Bool := Id.run do
  let base := 2^stride
  let n := caps.length
  let N := caps.sum
  let occ := pack base x
  let shift := stride*(n-1)
  let score := (rows.zip x).foldl (fun z (r,a) => z+a*(((r*occ) >>> shift)%base)) 0
  return n>0 && den>0 && n==x.length && n==rows.length && N>0 && N<base &&
     x.sum==N && ((caps.zip x).all (fun (u,v) => u>0 && v≤2*u)) &&
     score*den==8*N*N*num
end Witness
