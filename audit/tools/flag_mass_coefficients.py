"""Generate closed-interval certificates for the physical union-of-neighbourhoods inequalities."""
import ast
from fractions import Fraction
from pathlib import Path

SUITE = Path(__file__).resolve().parents[1]
ENGINE = SUITE.parent / "nexus_bound/cycles/b81_u4m2/engine_n8_u4m2.py"

def rational(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return Fraction(node.value)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        return rational(node.left) / rational(node.right)
    raise ValueError(ast.dump(node))

def triples():
    tree = ast.parse(ENGINE.read_text(encoding="utf-8-sig"))
    matrix, = [s.value for s in tree.body if isinstance(s, ast.Assign) and
               any(isinstance(t, ast.Name) and t.id=="U4M2_TRIPLES" for t in s.targets)]
    return [tuple(map(rational, row.elts)) for row in matrix.elts]

def product(*factors):
    values = [Fraction(1)]
    for left, right in factors:
        values = [left*x + right*y for x,y in zip(values+[0], [0]+values)]
    return values

def split(row, left, right):
    center, cross, outside = row
    a = (center-left, center-right)
    b = (1-left, 1-right)
    c = (Fraction(1,2)-left, Fraction(1,2)-right)
    m = (left,right)
    if (all(cross*x>=4*y for x,y in zip(product(a,a,b), product(m,m,c))) and
        all(outside*x>=4*y for x,y in zip(product(a,a,b,b), product(m,m,c,c)))):
        return None
    assert (right-left)>Fraction(1,2**14)
    midpoint=(right+left)/2
    return (midpoint, split(row,left,midpoint), split(row,midpoint,right))

def proof(row, branch, left, right, low, high, indent, depth):
    if branch is None:
        return [indent+f"apply mass_cell (l:={left}) (h:={right}) (by norm_num) {low} {high}",
                indent+"· intro i;fin_cases i <;> norm_num [cubic]",
                indent+"· intro i;fin_cases i <;> norm_num [quartic]"]
    mid,lchild,rchild=branch
    test = "h"+str(depth)
    lhs=proof(row,lchild,left,mid,low,test,indent+"  ",depth+1)
    rhs=proof(row,rchild,mid,right,"(le_of_not_ge "+test+")",high,indent+"  ",depth+1)
    lhs[0]=indent+"· "+lhs[0].lstrip()
    rhs[0]=indent+"· "+rhs[0].lstrip()
    return [indent+f"by_cases {test} : m≤{mid}",*lhs,*rhs]

def generate():
    for index,row in enumerate(triples()):
        lo,hi=Fraction(0),Fraction(1,2)
        name=f"mass_guard_{index}"
        declaration=[f"theorem {name} (m : ℝ) (low : 0≤m) (high : m≤1/2) :",
                     "    massGuard "+" ".join(f"({v})" for v in row)+" m := by"]
        tree=split(row,lo,hi)
        content=["import Main_FlagMassCell","namespace SparseHalfSuite.FlagMass",
                 "set_option maxHeartbeats 900000 in",*declaration,
                 *proof(row,tree,lo,hi,"low","high","  ",0),
                 "end SparseHalfSuite.FlagMass", "#print axioms SparseHalfSuite.FlagMass."+name]
        dest=SUITE/"lean_suite"/f"Main_FlagMassRow{index}.lean"
        data="\n".join(content)+"\n"
        if not dest.exists() or dest.read_text(encoding="utf-8")!=data:
            dest.write_text(data,encoding="utf-8")

if __name__=="__main__":
    generate()

